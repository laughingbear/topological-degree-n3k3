# r2_direct.py -- referee check R2: every lemma of the proof tested DIRECTLY on the full transfer instance (no abstraction, no tables,
# no max-plus), with my own encoder (e3ref.py), CaDiCaL 1.5.3 + totalizer cardinalities behind selector literals.
#   F: FIX <= 2;  U: ARC1 <= tgt(n), ARC2 <= tgt(m);  C_i: cube_i => ARC(arc_i) <= tgt - 1 (cases of the parity of t);
#   COVER: FIX >= 2 => some cube;  THEOREM: S <= tgt(n) + tgt(m) + 1.     Every SAT answer is re-evaluated by a solver-free evaluator.
# If a table of the certificate were too low (unsound abstraction), a lemma would fail here.
# Run: python3 -I r2_direct.py <dir of e3ref.py> <certificate_branch.json> <out.jsonl> V [V ...]
import sys, json, itertools, time
sys.path.insert(0, sys.argv[1])
import e3ref as R
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def ev_bracket(chi, T, N): return R.perm_sign(T) * chi[tuple(sorted(T))] * (-1 if len(set(T) & N) % 2 else 1)
def ev_slot(chi, V, t, u, j):
    N = R.TWIST(u, t); g, subs = R.facet_and_subs(V, u, j); a = ev_bracket(chi, g, N); b = [ev_bracket(chi, h, N) for h in subs]
    return 1 if (a == 1 and all(x == -1 for x in b)) else (-1 if (a == -1 and all(x == 1 for x in b)) else 0)
def ev_relations(chi, E):
    bad = 0
    for r in E.rel_log:
        if r[0] == 'R':
            Q = r[1]; s = {(1 if i % 2 == 0 else -1) * chi[Q[:i] + Q[i + 1:]] for i in range(5)}; bad += (len(s) == 1)
        else:
            six, s = r[1], r[2]; a, b, c, d = sorted(set(six) - set(s)); B = lambda p, q: ev_bracket(chi, s + (p, q), frozenset())
            bad += (B(a, b) * B(c, d) == -B(a, c) * B(b, d) == B(a, d) * B(b, c))
    return bad

class Direct:
    def __init__(self, V, t):
        self.V, self.t = V, t; self.E, self.sl = R.full_instance(V, t); self.sp = R.split(V, t); self.lab = R.labels(V, t)
        self.S = Solver(name='cadical153', bootstrap_with=self.E.cl); self.top = self.E.n; self.sel = {}; self.nsat = 0; self.nunsat = 0
        ed = sorted(e for k in self.sp for e in self.sp[k]); assert ed == list(range(V)), 'edges not partitioned'
        self.terms = {k: [(u, j) for e in self.sp[k] for (u, j) in R.slots_on_edge(V, t, e)] for k in self.sp}
        allt = sum(self.terms.values(), []); assert len(allt) == len(set(allt)) == 3 * (V - 4) and set(allt) == set(self.sl), 'slots not partitioned'
        self.terms['S'] = allt
    def ge(self, key, K):
        """selector literal for: total of the piece `key` >= K   (None if impossible by counting, [] if trivial)"""
        terms = self.terms[key]; n = len(terms)
        if K > n: return None
        if K <= -n: return []
        if (key, K) not in self.sel:
            lits = [l for tm in terms for l in (self.sl[tm][0], -self.sl[tm][1])]           # true count = total + n
            c = CardEnc.atleast(lits=lits, bound=K + n, top_id=self.top, encoding=EncType.totalizer); self.top = max(self.top, c.nv) + 1; s = self.top
            for cl in c.clauses: self.S.add_clause(cl + [-s])
            self.sel[(key, K)] = s
        return [self.sel[(key, K)]]
    def cube(self, case): return [s * self.E.var([self.lab[a] for a in f]) for f, s in case['cube']]
    def solve(self, assume, want):
        """solve; on SAT evaluate the model without the solver and return {piece: value}; `want` = list of (key, K) that must hold in the model"""
        if not self.S.solve(assumptions=assume): self.nunsat += 1; return None
        self.nsat += 1; mdl = self.S.get_model(); V, t = self.V, self.t
        chi = {S4: (1 if mdl[i - 1] > 0 else -1) for S4, i in self.E.ids.items()}
        assert ev_relations(chi, self.E) == 0, 'model violates a relation'
        val = {k: sum(ev_slot(chi, V, t, u, j) for (u, j) in self.terms[k]) for k in self.terms}
        assert val['S'] == val['FIX'] + val['ARC1'] + val['ARC2']
        for key, K in want: assert val[key] >= K, ('cardinality encoding wrong', key, K, val)
        return val

def run(V, t, cert):
    t0 = time.time(); b = (V - 3) // 2; n, m = t - 4, V - t - 3; D = Direct(V, t); par = 'even' if t % 2 == 0 else 'odd'
    claimed = (par == 'even' and 6 <= t <= V - 5) or (par == 'odd' and 5 <= t <= V - 4)
    r = {'V': V, 't': t, 'b': b, 'n': n, 'm': m, 'parity': par, 'claimed': claimed, 'clauses': len(D.E.cl), 'ok': True}
    def expect(name, cond): r[name] = bool(cond); r['ok'] = r['ok'] and bool(cond)
    def unsat(key, K, extra=()):
        a = D.ge(key, K); return a is None or D.solve(a + list(extra), [(key, K)]) is None
    def sat(key, K, extra=()):
        a = D.ge(key, K); return a is not None and D.solve(a + list(extra), [(key, K)]) is not None
    def maximum(key, hi, extra=()):
        K = hi
        while not sat(key, K, extra): K -= 1
        return K
    bound = R.tgt(n) + R.tgt(m) + 1; assert bound == (3 * b - 5 if par == 'even' else 3 * b - 4)
    r['max_S'] = maximum('S', bound + 2); r['max_FIX'] = maximum('FIX', 4); r['max_ARC1'] = maximum('ARC1', R.tgt(n) + 2); r['max_ARC2'] = maximum('ARC2', R.tgt(m) + 2)
    r['bound'] = bound
    if claimed:
        expect('theorem: max S <= bound', r['max_S'] <= bound); r['attained_in_relaxation'] = r['max_S'] == bound
        expect('F: max FIX <= 2', r['max_FIX'] <= 2); expect('U1: max ARC1 <= tgt(n)', r['max_ARC1'] <= R.tgt(n)); expect('U2: max ARC2 <= tgt(m)', r['max_ARC2'] <= R.tgt(m))
        cases = cert['cases'][par]; rows = []
        for i, case in enumerate(cases):
            key = 'ARC%d' % case['arc']; k = n if case['arc'] == 1 else m; cu = D.cube(case)
            feas = D.S.solve(assumptions=cu); ok = unsat(key, R.tgt(k), cu)                     # cube and ARC >= tgt: must be UNSAT
            mx = maximum(key, R.tgt(k) - 1, cu) if feas else None
            a2 = D.ge('FIX', 2); withfix = D.solve(a2 + cu, [('FIX', 2)]) is not None
            rows.append({'case': i, 'arc': case['arc'], 'cube_feasible': feas, 'lemma_holds': ok, 'max_ARC_under_cube': mx, 'tgt-1': R.tgt(k) - 1, 'cube_and_FIX>=2_feasible': withfix})
            r['ok'] = r['ok'] and ok
        r['cases'] = rows; expect('all case lemmas hold', all(x['lemma_holds'] for x in rows))
        blocking_sel = []
        for case in cases:                                                                    # "no cube holds", behind one selector
            pass
        D.top += 1; s = D.top
        for case in cases: D.S.add_clause([-l for l in D.cube(case)] + [-s])
        expect('cover: FIX >= 2 and no cube is UNSAT', D.solve(D.ge('FIX', 2) + [s], [('FIX', 2)]) is None)
        expect('control: no cube (no FIX demand) is SAT', D.solve([s], []) is not None)
    r['sat_calls'] = D.nsat; r['unsat_calls'] = D.nunsat; r['sec'] = round(time.time() - t0, 1); D.S.delete(); return r

if __name__ == '__main__':
    cert = json.load(open(sys.argv[2])); out = open(sys.argv[3], 'a')
    for V in [int(x) for x in sys.argv[4:]]:
        for t in range(4, V - 2):
            r = run(V, t, cert); out.write(json.dumps(r) + '\n'); out.flush()
            print('V', V, 't', t, r['parity'], 'claimed' if r['claimed'] else 'UNCLAIMED', '| max S', r['max_S'], 'bound', r['bound'], '| FIX', r['max_FIX'], '| ARC1', r['max_ARC1'], R.tgt(r['n']),
                  '| ARC2', r['max_ARC2'], R.tgt(r['m']), '| ok', r['ok'], '| sat/unsat calls', r['sat_calls'], r['unsat_calls'], '| sec', r['sec'], flush=True)
