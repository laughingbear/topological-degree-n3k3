# P300-P302 (2026-12-08, Fable 5.1): sink-pattern tools for the three-column law, real system (all signs shared), F_R + two P293 sets.
#   pattern_solver(R, k, S)      -> (solver, assume): k columns glued on S (S = full state for the real system); assume(pats) builds
#                                   assumptions for per-column sink patterns (+1/-1 forced sink, 0 = not a sink either way)
#   pair_core(R, first, second, i1, i2) -> minimal relation core + facts for "full first, full second, then +sinks at rows i1, i2"
#   trace_six(R, a, seq)         -> the unit-propagation chain of the "j j j" lemma on the six relations (P300)
# Run: python3 p302_patterns.py   (reproduces: rung-3 third-column table after A B; rung-2/3 j j j traces; pair cores (2,4),(2,6) at rung 3)
import sys, os, itertools, random, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Cadical153
import p296_lib as L
J = L.J
def psign(t):
    inv = sum(1 for a in range(len(t)) for b in range(a+1, len(t)) if t[a] > t[b]); return 1 if inv % 2 == 0 else -1
FULL = lambda R: L.full(list(range(R+2)) + [J])
def sixes_of(R, c, shapes=True):
    s = list(itertools.combinations(list(range(R+1)) + [c, c+1], 6))
    if shapes: s += [(0, 1, R, R+1, c, c+1), (0, R-1, R, R+1, c, c+1)]
    return s
def gp_clauses(lit, six, extra=()):
    cl = []
    for sig in itertools.combinations(sorted(six), 2):
        rest = [x for x in sorted(six) if x not in sig]; a, b, c, d = rest
        Lg = [lit(sig+(a,b)), lit(sig+(c,d)), lit(sig+(a,c)), lit(sig+(b,d)), lit(sig+(a,d)), lit(sig+(b,c))]
        for bits in itertools.product((0,1), repeat=6):
            t1 = 1 if bits[0]==bits[1] else -1; t2 = -(1 if bits[2]==bits[3] else -1); t3 = 1 if bits[4]==bits[5] else -1
            if t1 == t2 == t3: cl.append([(-l if bt else l) for l, bt in zip(Lg, bits)] + list(extra))
    return cl
def glued_lit_factory(R, k, S):
    c0 = R + 2; Sset = set(tuple(x) for x in S); var = {}; nv = [0]
    def v(key):
        if key not in var: nv[0] += 1; var[key] = nv[0]
        return var[key]
    def lit_fn(c):
        def lit(t):
            S4 = tuple(sorted(t)); owner = None
            if c in S4 and c + 1 not in S4:
                canon = tuple(J if x == c else x for x in S4)
                if canon not in Sset and c > c0: owner = ('R', c)
            elif c + 1 in S4 and c not in S4:
                canon = tuple(J if x == c + 1 else x for x in S4)
                if canon not in Sset and c + 1 < c0 + k: owner = ('L', c + 1)
            elif c not in S4 and c + 1 not in S4:
                if S4 not in Sset: owner = ('A', c)
            return v((S4, owner)) * psign(t)
        return lit
    return lit_fn, var, nv
def pattern_solver(R, k, S, shapes=True):
    c0 = R + 2; lit_fn, var, nv = glued_lit_factory(R, k, S); cl = []; lits = {}
    for ci, c in enumerate(range(c0, c0 + k)):
        lit = lit_fn(c)
        for six in sixes_of(R, c, shapes): cl += gp_clauses(lit, six)
        for i in range(1, R+1):
            Gc = (i, i+1, c, c+1); subs = [Gc[:b] + (0,) + Gc[b+1:] for b in range(4)]
            nv[0] += 1; nn = nv[0]; nv[0] += 1; npos = nv[0]
            cl.append([lit(Gc)] + [-lit(x) for x in subs] + [-nn]); cl.append([-lit(Gc)] + [lit(x) for x in subs] + [-npos])
            lits[(ci, i)] = (lit(Gc), [lit(x) for x in subs], nn, npos)
    so = Cadical153(bootstrap_with=cl)
    def assume(pats):
        ass = []
        for ci, pat in enumerate(pats):
            for i, s in enumerate(pat, 1):
                g, subs, nn, npos = lits[(ci, i)]
                if s == 1: ass += [g] + [-x for x in subs]
                elif s == -1: ass += [-g] + [x for x in subs]
                else: ass += [nn, npos]
        return ass
    return so, assume
def checker(R):
    A = tuple(1 if i % 2 == 0 else 0 for i in range(1, R+1)); B = tuple(1 - x for x in A); return A, B
nm = lambda p: ''.join('+' if s == 1 else ('-' if s == -1 else '.') for s in p)
def third_column_table(R, first, second, gain):
    so, assume = pattern_solver(R, 3, FULL(R)); res = {"unit": 0, "search": [], "sat": []}
    for p in itertools.product((-1, 0, 1), repeat=R):
        if sum(p) != gain: continue
        ass = assume([first, second, p]); ok, _ = so.propagate(assumptions=ass)
        if not ok: res["unit"] += 1
        elif so.solve(assumptions=ass): res["sat"].append(nm(p))
        else: res["search"].append(nm(p))
    so.delete(); return res
def pair_core(R, first, second, i1, i2, rounds=6, shapes=True):
    c0 = R + 2; pts = list(range(R+2)) + [c0, c0+1, c0+2, c0+3]
    var = {T: n+1 for n, T in enumerate(itertools.combinations(pts, 4))}; lit = lambda t: var[tuple(sorted(t))] * psign(t)
    nv = len(var); hard = []; sel = {}
    for c in (c0, c0+1, c0+2):
        for six in sixes_of(R, c, shapes):
            for sig in itertools.combinations(sorted(six), 2):
                rest = [x for x in sorted(six) if x not in sig]; nv += 1; sel[nv] = ('GP', c - c0, sig, tuple(rest))
                hard += gp_clauses(lit, six, extra=[-nv]) if False else []
                a, b, cc, d = rest
                Lg = [lit(sig+(a,b)), lit(sig+(cc,d)), lit(sig+(a,cc)), lit(sig+(b,d)), lit(sig+(a,d)), lit(sig+(b,cc))]
                for bits in itertools.product((0,1), repeat=6):
                    t1 = 1 if bits[0]==bits[1] else -1; t2 = -(1 if bits[2]==bits[3] else -1); t3 = 1 if bits[4]==bits[5] else -1
                    if t1 == t2 == t3: hard.append([(-l if bt else l) for l, bt in zip(Lg, bits)] + [-nv])
    def sinkl(i, c): Gc = (i, i+1, c, c+1); return [lit(Gc)] + [-lit(Gc[:b] + (0,) + Gc[b+1:]) for b in range(4)]
    ass = []
    for ci, pat in enumerate((first, second)):
        for i, s in enumerate(pat, 1):
            if s == 1: ass += sinkl(i, c0 + ci)
    ass += sinkl(i1, c0+2) + sinkl(i2, c0+2)
    for ci in range(3):
        for i in range(1, R+1):
            Gc = (i, i+1, c0+ci, c0+ci+1); subs = [Gc[:b] + (0,) + Gc[b+1:] for b in range(4)]
            nv += 1; sel[nv] = ('nonneg', ci, i, ()); hard.append([lit(Gc)] + [-lit(x) for x in subs] + [-nv])
            if ci < 2 and (first, second)[ci][i-1] == 0:
                nv += 1; sel[nv] = ('nonpos', ci, i, ()); hard.append([-lit(Gc)] + [lit(x) for x in subs] + [-nv])
    so = Cadical153(bootstrap_with=hard); assert not so.solve(assumptions=ass + list(sel)), "SAT"
    core = [x for x in so.get_core() if x in sel]; best = None
    for r in range(rounds):
        cur = list(core); random.Random(r).shuffle(cur); n = 0
        while n < len(cur):
            t = cur[:n] + cur[n+1:]
            if not so.solve(assumptions=ass + t): cur = t
            else: n += 1
        if best is None or len(cur) < len(best): best = cur
    ok, _ = so.propagate(assumptions=ass + best); so.delete()
    f = lambda x: ''.join(('c%d' % (y - c0)) if y >= c0 else str(y) for y in x)
    rels = [(c, 'sigma=' + f(s), 'on ' + f(r)) for k_, c, s, r in (sel[x] for x in sorted(best)) if k_ == 'GP']
    facts = [f"{k_} row {i} col {ci}" for k_, ci, i, r in (sel[x] for x in sorted(best)) if k_ != 'GP']
    return rels, facts, (not ok)
def trace_six(R, a, seq="ABA"):
    """the j j j lemma's chain: unit propagation on the six relations with sigma through m = a+1 (P300)"""
    c0 = R + 2; m = a + 1; pts = list(range(R+2)) + [c0, c0+1, c0+2, c0+3]
    var = {T: i+1 for i, T in enumerate(itertools.combinations(pts, 4))}; lit = lambda t: var[tuple(sorted(t))] * psign(t)
    f = lambda x: ''.join(('c%d' % (y - c0)) if y >= c0 else str(y) for y in x)
    rels = [((0, m), (a, a+2, c0, c0+1)), ((m, c0+1), (0, a, a+2, c0)), ((m, c0+1), (0, a, a+2, c0+2)), ((m, c0+2), (0, a, a+2, c0+1)),
            ((0, m), (a, a+2, c0+2, c0+3)), ((m, c0+2), (0, a, a+2, c0+3))]
    cl = []
    for sig, (p, q, r, s_) in rels:
        Lg = [lit(sig+(p,q)), lit(sig+(r,s_)), lit(sig+(p,r)), lit(sig+(q,s_)), lit(sig+(p,s_)), lit(sig+(q,r))]
        for bits in itertools.product((0,1), repeat=6):
            t1 = 1 if bits[0]==bits[1] else -1; t2 = -(1 if bits[2]==bits[3] else -1); t3 = 1 if bits[4]==bits[5] else -1
            if t1 == t2 == t3: cl.append(([(-l if bt else l) for l, bt in zip(Lg, bits)], f"GP sigma={f(sig)} on {f((p,q,r,s_))}"))
    ass = []
    for ci, P in enumerate(seq):
        c = c0 + ci
        for i in range(1, R+1):
            Gc = (i, i+1, c, c+1); subs = [Gc[:b] + (0,) + Gc[b+1:] for b in range(4)]
            if (i % 2 == 0) == (P == 'A'): ass += [lit(Gc)] + [-lit(s) for s in subs]
            else: cl.append(([lit(Gc)] + [-lit(s) for s in subs], f"({i},c{ci}) not a negative sink"))
    inv = {v_: k for k, v_ in var.items()}; val = {abs(l): (1 if l > 0 else -1) for l in ass}; steps = []
    while True:
        fired = False
        for clause, why in cl:
            st = [val.get(abs(l), 0) * (1 if l > 0 else -1) for l in clause]
            if 1 in st: continue
            unk = [i for i, s in enumerate(st) if s == 0]
            if not unk: steps.append(f"CONTRADICTION: [{why}] fully falsified"); return steps
            if len(unk) == 1:
                l = clause[unk[0]]; val[abs(l)] = 1 if l > 0 else -1; steps.append(f"chi({f(inv[abs(l)])}) = {val[abs(l)]:+d}   [{why}]"); fired = True
        if not fired: steps.append("stuck"); return steps
if __name__ == "__main__":
    for R in (4, 6):
        a = R // 2; print(f"j j j trace, rung {R//2}, a = {a}:"); [print("  " + s) for s in trace_six(R, a)]
    A, B = checker(6); r = third_column_table(6, A, B, 2); print("rung 3 after A B, gain-2 third column:", {k: (v if k == 'unit' else v[:5]) for k, v in r.items()})
    for pr in ((2, 4), (2, 6)):
        rels, facts, prop = pair_core(6, A, B, *pr); print(f"rung 3 pair {pr}: {len(rels)} relations, propagation-refuted {prop}; facts {facts}")
