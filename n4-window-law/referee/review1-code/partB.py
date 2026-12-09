"""Referee's own re-derivation of Part B (gap lemma: two full columns => next column gains <= 1), all from section 0.
Columns 1,2,3 of the README are columns k = 0,1,2 here (column pairs (c0,c1), (c1,c2), (c2,c3)).  Order AB: column 0 = A (even rows
+ sinks), column 1 = B (odd rows).  Order BA: the reverse.  Column 2 is the free column with + sinks at rows i < i'.

python3 -I partB.py sat R ...         gap lemma by my SAT encoding, every pair, both orders
python3 -I partB.py steps R ...       steps (a),(b) by my propagation restricted to the triple's 6-set, with the chain printed
python3 -I partB.py blocks R ...      TOP/WALK/BOTTOM/PLUS in both orders with my encoder, template fingerprints
python3 -I partB.py pairs R ...       every pair by propagation + at most one case split (as a reading aid)
"""
import sys, os, itertools, json
sys.path.insert(0, os.path.dirname(__file__))
from myprop import *

K = 3

def pattern_rows(R, name):
    return frozenset(r for r in range(1, R + 1) if (r % 2 == 0) == (name == 'A'))

def order_patterns(R, order):
    return [pattern_rows(R, order[0]), pattern_rows(R, order[1])]

# ---------- hypotheses ----------
def full_col_hyps(R, k, rows_sink, rows_used):
    """units and clauses for a full column k with + sinks at rows_sink; facts only for rows in rows_used"""
    units = []; clauses = []
    for r in rows_used:
        if r in rows_sink:
            units += sink_units(R, r, k, 1)
        else:
            clauses.append(not_sink_clause(R, r, k, -1)); clauses.append(not_sink_clause(R, r, k, 1))
    return units, clauses

class Tracer:
    """propagation with reasons, restricted to a relation list"""
    def __init__(self, R, rels, clauses, units):
        self.R = R; self.rels = rels; self.clauses = clauses; self.st = State(); self.chain = []; self.contra = None
        try:
            for t, s, why in units:
                if self.st.set(t, s):
                    self.chain.append((t, s, why))
        except Contra as e:
            self.contra = ("units conflict", e.args)
    def run(self):
        if self.contra:
            return True
        try:
            changed = True
            while changed:
                changed = False
                for sig, rest in self.rels:
                    before = len(self.st.val)
                    if propagate_relation(self.st, sig, rest):
                        changed = True
                        # find what was set
                        new = [(k, v) for k, v in self.st.val.items()][-1]
                        self.chain.append((new[0], new[1], ('GP', sig, rest)))
                for cl in self.clauses:
                    if propagate_clause(self.st, cl):
                        changed = True
                        new = [(k, v) for k, v in self.st.val.items()][-1]
                        self.chain.append((new[0], new[1], ('clause', cl[0][0])))
        except Contra as e:
            self.contra = e.args
            return True
        return False

def fmt(R, t):
    return "(" + ",".join(f"c{x - R - 2}" if x >= R + 2 else str(x) for x in t) + ")"

# ---------- steps (a), (b) ----------
def step_check(R, order, i, step, verbose=True):
    """step (a): + sink at i (col 2), row i+1 not a - sink  =>  chi(0,c2,i+2,c3) = +1  i.e. chi(0,i+2,c2,c3) = -1
       step (b): + sink at i (col 2), row i-1 not a - sink  =>  chi(0,c2,i-1,c3) = -1  i.e. chi(0,i-1,c2,c3) = +1
       using only relations of the 6-set {0, triple} u {c2,c3} and column-1 (=k=1) facts on the triple's rows."""
    c2, c3 = R + 4, R + 5
    pats = order_patterns(R, order)
    if step == 'a':
        trip = (i, i + 1, i + 2); nb = i + 1; goal = ((0, i + 2, c2, c3), -1)
    else:
        trip = (i - 1, i, i + 1); nb = i - 1; goal = ((0, i - 1, c2, c3), +1)
    if not (1 <= trip[0] and trip[-1] <= R + 1):
        return None
    rels = []
    mid = trip[1]
    for cp in range(K):
        six = (0,) + trip + (R + 2 + cp, R + 3 + cp)
        for sig in itertools.combinations(six, 2):
            if mid not in sig: continue          # "the six relations sigma containing the middle vertex of the triple"
            rest = tuple(x for x in six if x not in sig)
            rels.append((sig, rest))
    units = []; cl1 = []
    for k in (0, 1):   # all sink facts of the two full columns; non-sink clauses only on the triple's rows
        for r in pats[k]:
            units += [(t, s, (f'col{k} sink row', r)) for t, s in sink_units(R, r, k, 1)]
        for r in trip:
            if 1 <= r <= R and r not in pats[k]:
                cl1.append(not_sink_clause(R, r, k, -1)); cl1.append(not_sink_clause(R, r, k, 1))
    units += [(t, s, ('sink col2 row', i)) for t, s in sink_units(R, i, 2, 1)]
    units += [(goal[0], -goal[1], ('ASSUME negation of goal',))]
    clauses = cl1 + [not_sink_clause(R, nb, 2, -1)]
    T = Tracer(R, rels, clauses, units)
    contra = T.run()
    if verbose:
        print(f"R={R} {order} step ({step}) at row {i}: goal chi{fmt(R, goal[0])} = {goal[1]:+d}: {'DERIVED (negation refuted)' if contra else 'NOT derived'}")
        if contra:
            for t, s, why in T.chain:
                if why[0] in ('GP', 'clause'):
                    print(f"     chi{fmt(R, t)} = {s:+d}   by {why[0]} {fmt(R, why[1]) if why[0]=='GP' else ''}{fmt(R, why[2]) if why[0]=='GP' else ''}")
            print("     CONTRADICTION:", T.contra)
    return contra

# ---------- blocks ----------
def block(R, order, labelsets, fact_rows, col2_sinks, col2_nonneg, inputs, goals, allrels):
    """propagation implication with ONLY relations whose row labels lie in one of the labelsets (0 included), full-column facts for
    rows in fact_rows, column-2 sinks / non-negative-sink clauses as listed, input units.  goals None: expect contradiction."""
    pats = order_patterns(R, order)
    cols = set(range(R + 2, R + 2 + K + 1))
    rels = [(sig, rest) for sig, rest in allrels if any((set(sig + rest) - cols) <= L for L in labelsets)]
    units = []; clauses = []
    for k in (0, 1):   # all sink facts of the two full columns; non-sink clauses only on fact_rows (as in the authors' blocks)
        for r in pats[k]:
            units += sink_units(R, r, k, 1)
        for r in fact_rows:
            if 1 <= r <= R and r not in pats[k]:
                clauses.append(not_sink_clause(R, r, k, -1)); clauses.append(not_sink_clause(R, r, k, 1))
    for r in col2_sinks:
        units += sink_units(R, r, 2, 1)
    for r in col2_nonneg:
        clauses.append(not_sink_clause(R, r, 2, -1))
    units += list(inputs)
    st = State()
    try:
        for t, s in units:
            st.set(t, s)
    except Contra:
        return (goals is None), len(rels), None
    contra = fixpoint(st, rels, clauses)
    if goals is None:
        return contra, len(rels), st
    if contra:
        return False, len(rels), st   # inconsistent inputs would make the implication vacuous: report as failure to be safe
    return all(st.get(t) == s for t, s in goals), len(rels), st

def mirror_spec(R, spec):
    """B A version of an A B block: vertex x -> R+2-x (0 and columns fixed), row r -> R+1-r, chi -> -chi on ordered tuples"""
    c0 = R + 2
    pi = lambda v: v if (v == 0 or v >= c0) else R + 2 - v
    mt = lambda T: tuple(pi(v) for v in T)
    labelsets, fact_rows, s2, n2, inputs, goals = spec
    return ([set(pi(v) for v in L) for L in labelsets], [R + 1 - r for r in fact_rows], [R + 1 - r for r in s2], [R + 1 - r for r in n2],
            [(mt(T), -s) for T, s in inputs], None if goals is None else [(mt(T), -s) for T, s in goals])

def ab_specs(R, i):
    """the four block specs for the A B end pair (i, 2j), in A-B coordinates"""
    c0 = R + 2; c1, c2, c3 = c0 + 1, c0 + 2, c0 + 3
    q, p = R, R - 1; a, b = i, i + 2
    TS = [((0, b, c2, c3), -1), ((0, a, b, c2), +1), ((a, b, c1, c2), -1), ((a, b, c2, c3), +1)]
    specs = {}
    specs['TOP'] = ([{0, a, a + 1, b, b + 1}], list(range(a, b + 1)), [i], [i + 1], [], TS + [((b, b + 1, c1, c2), +1)])
    for x in range(b, R - 3, 2):
        specs[f'WALK{x}'] = ([{0, x, x + 1, x + 2, x + 3}, {0, b, x + 1, x + 2}, {0, b, x + 2, x + 3}], list(range(x, x + 3)), [], [],
                             [((x, x + 1, c1, c2), +1), ((b, x + 1, c1, c2), +1)], [((x + 2, x + 3, c1, c2), +1), ((b, x + 3, c1, c2), +1)])
    inv = [((p - 1, p, c1, c2), +1), ((b, p, c1, c2), +1)]
    specs['BOTTOM'] = ([{0, p - 1, p, q}, {0, p, q, q + 1}, {0, a, b, p}, {0, b, p, q}], list(range(p - 1, q + 1)), [i, q], [p],
                       TS + inv + [((0, b, q, c2), -1)], None)
    specs['PLUS'] = ([{0, a, b, q}], [], [i, q], [], TS[:2] + [((0, b, q, c2), +1)], None)
    return specs

def fingerprint(R, spec, st_rels_used):
    pass

def run_blocks(R, verbose=True):
    allrels = all_relations(R, K)
    out = {}
    for order in ('AB', 'BA'):
        for i in range(2, R - 3, 2):
            specs = ab_specs(R, i)
            res = {}
            for name, spec in specs.items():
                sp = spec if order == 'AB' else mirror_spec(R, spec)
                ok, nrel, st = block(R, order, sp[0], sp[1], sp[2], sp[3], sp[4], sp[5], allrels)
                res[name] = (ok, nrel)
            out[(order, i)] = res
            if verbose:
                pair = (i, R) if order == 'AB' else (1, R + 1 - i)
                print(f"R={R} {order} end pair {pair}: " + "  ".join(f"{n}={'ok' if v[0] else 'FAIL'}({v[1]})" for n, v in res.items()), flush=True)
    return out

# ---------- SAT check of the gap lemma ----------
def sat_gap(R):
    from sat_cross import build
    from pysat.solvers import Cadical153
    from myprop import psign
    res = {}
    for order in ('AB', 'BA'):
        pats = order_patterns(R, order)
        par = 0 if order == 'AB' else 1
        rows = [r for r in range(1, R + 1) if r % 2 == par]  # free-column + sinks avoid column-1 sink rows (H2)
        for i, i2 in itertools.combinations(rows, 2):
            cnf, pool, _ = build(R, K, -100)
            def lit(t, s):
                return pool.id(('chi', tuple(sorted(t)))) * s * psign(t)
            for k in (0, 1):
                u, c = full_col_hyps(R, k, pats[k], range(1, R + 1))
                for t, s in u: cnf.append([lit(t, s)])
                for cl in c: cnf.append([lit(t, s) for t, s in cl])
            for r in (i, i2):
                for t, s in sink_units(R, r, 2, 1): cnf.append([lit(t, s)])
            for r in (i + 1, i2 - 1):
                cnf.append([lit(t, s) for t, s in not_sink_clause(R, r, 2, -1)])
            with Cadical153(bootstrap_with=cnf.clauses) as s:
                sat = s.solve()
            res[(order, i, i2)] = sat
            print(f"R={R} {order} pair ({i},{i2}) with rows {i+1},{i2-1} not - sinks: {'SAT (lemma FAILS)' if sat else 'UNSAT (lemma holds)'}", flush=True)
    return res

if __name__ == "__main__":
    mode = sys.argv[1]
    for a in sys.argv[2:]:
        R = int(a)
        if mode == 'sat':
            sat_gap(R)
        elif mode == 'steps':
            for order in ('AB', 'BA'):
                par = 0 if order == 'AB' else 1
                for i in range(1, R + 1):
                    if i % 2 != par: continue
                    for step in ('a', 'b'):
                        step_check(R, order, i, step, verbose=(R == int(sys.argv[2]) and i in (2, 3, R-2, R-1)))
        elif mode == 'stepsummary':
            for order in ('AB', 'BA'):
                par = 0 if order == 'AB' else 1
                line = []
                for i in range(1, R + 1):
                    if i % 2 != par: continue
                    for step in ('a', 'b'):
                        r = step_check(R, order, i, step, verbose=False)
                        if r is not None: line.append(f"{step}{i}:{'yes' if r else 'NO'}")
                print(f"R={R} {order}: " + " ".join(line))
        elif mode == 'blocks':
            run_blocks(R)
