# r1_tables.py -- referee check R1: every table of certificate_branch.json recomputed with my own encoder (e3ref.py), MiniSat 2.2
# (a solver neither the author nor the Opus checks used), at instances nobody used before; Lemma F; the two covers; own max-plus.
# Run: python3 -I r1_tables.py <dir of e3ref.py> <certificate_branch.json> <out.json> [instances "V,t,shift;..."]
import sys, json, itertools, time
sys.path.insert(0, sys.argv[1])
import e3ref as R
from pysat.solvers import Solver
SOLVER = 'minisat22'
NEGC = -10**6                      # the certificate's code for minus infinity

class LM:
    def __init__(self, V, t, free, edges):
        self.E, self.sl = R.local_model(V, t, free, edges); self.lab = R.labels(V, t); self.S = Solver(name=SOLVER, bootstrap_with=self.E.cl)
        self.pats = sorted(itertools.product((1, 0, -1), repeat=len(self.sl)), key=lambda v: -sum(v))
    def fixedlit(self, four, sg): return sg * self.E.var([self.lab[a] for a in four])
    def state(self, bits, p, q): return [(1 if (q >> i) & 1 else -1) * self.E.var([self.lab[a] for a in b] + [p]) for i, b in enumerate(bits)]
    def exact(self, vec):
        out = []
        for (p, m), a in zip(self.sl, vec): out += [p] if a == 1 else ([m] if a == -1 else [-p, -m])
        return out
    def mx(self, assume):
        """exact maximum of the slot total; None = infeasible"""
        if not self.S.solve(assumptions=assume): return None
        for vec in self.pats:
            if self.S.solve(assumptions=assume + self.exact(vec)): return sum(vec)
        raise RuntimeError('no pattern')
    def close(self): self.S.delete()

def tables(V, t, arc, bits, cube, shift):
    pts = R.arc_points(V, t, arc); ed = R.split(V, t)['ARC%d' % arc]; n = 1 << len(bits); j = pts[shift]; assert j + 1 in pts
    assert ed[0] + 1 == pts[0] and ed[-1] == pts[-1] and len(ed) == len(pts) + 1
    A = LM(V, t, (pts[0],), [ed[0]]); ca = [A.fixedlit(f, s) for f, s in cube]; L = [A.mx(ca + A.state(bits, pts[0], q)) for q in range(n)]; A.close()
    B = LM(V, t, (pts[-1],), [ed[-1]]); cb = [B.fixedlit(f, s) for f, s in cube]; Rv = [B.mx(cb + B.state(bits, pts[-1], q)) for q in range(n)]; B.close()
    C = LM(V, t, (j, j + 1), [j]); cc = [C.fixedlit(f, s) for f, s in cube]
    fl = [C.S.solve(assumptions=cc + C.state(bits, j, q)) for q in range(n)]; fr = [C.S.solve(assumptions=cc + C.state(bits, j + 1, q)) for q in range(n)]
    W = [[(C.mx(cc + C.state(bits, j, q) + C.state(bits, j + 1, r)) if fl[q] and fr[r] else None) for r in range(n)] for q in range(n)]
    nslots = (len(A.sl), len(C.sl), len(B.sl)); C.close()
    return {'L': L, 'R': Rv, 'W': W}, nslots
def conv(T):
    f = lambda x: None if x <= NEGC // 2 else x
    return {'L': [f(x) for x in T['L']], 'R': [f(x) for x in T['R']], 'W': [[f(x) for x in r] for r in T['W']]}

# ---- own max-plus: None = minus infinity ----
def vm(v, A):
    out = []
    for j in range(len(A[0])):
        c = [v[i] + A[i][j] for i in range(len(v)) if v[i] is not None and A[i][j] is not None]; out.append(max(c) if c else None)
    return out
def dot(v, w):
    c = [a + b for a, b in zip(v, w) if a is not None and b is not None]; return max(c) if c else None
def le_shift(w, v, c):        # w <= v + c componentwise, minus infinity on the left passes, finite on the left needs finite on the right
    return all(wi is None or (vi is not None and wi <= vi + c) for wi, vi in zip(w, v))
def period(T, parity, short, nmax=400):
    """returns (k0, bounds checked directly up to n0 + 2 k0, info); raises if the lemma's bound fails anywhere up to nmax"""
    n0 = 2 if parity == 'even' else 1; v = T['L'] if n0 == 1 else vm(T['L'], T['W']); k0 = None; vals = []; info = {}
    k = 0; n = n0
    while n <= nmax:
        bd = dot(v, T['R']); assert bd is not None and bd <= R.tgt(n) - short, ('bound fails', parity, n, bd)
        w = vm(vm(v, T['W']), T['W'])
        if k0 is None:
            vals.append([n, bd])
            if le_shift(w, v, 3):
                k0 = k; info = {'fails_before_k0': info.get('fails_before_k0', []), 'neg_inf_in_v_k0': sum(x is None for x in v), 'neg_inf_in_v_k0+1': sum(x is None for x in w), 'tight_at_n': [x for x in vals if x[1] == R.tgt(x[0]) - short]}
            else:
                info.setdefault('fails_before_k0', []).append({'k': k, 'finite_violations': sum(1 for wi, vi in zip(w, v) if wi is not None and vi is not None and wi > vi + 3),
                                                              'inf_violations': sum(1 for wi, vi in zip(w, v) if wi is not None and vi is None)})
        else:
            assert le_shift(w, v, 3), ('period inequality fails later', n)        # must persist (monotonicity); checked, not assumed
        v = w; k += 1; n += 2
    assert k0 is not None; return k0, vals, info

def fixed(V, t, cases, log):
    M = LM(V, t, (), R.split(V, t)['FIX']); assert len(M.sl) == 7
    order = [(u, j) for e in R.split(V, t)['FIX'] for (u, j) in R.slots_on_edge(V, t, e)]
    assert order == [(0, t - 1), (1, t - 1), (0, t), (1, t), (t, V - 1), (t, 0), (t, 1)]
    feas = [list(v) for v in M.pats if sum(v) >= 2 and M.S.solve(assumptions=M.exact(v))]
    mxF = M.mx([]); res = {'V': V, 't': t, 'max_FIX': mxF, 'patterns_FIX>=2': sorted(feas)}
    for parity in ('even', 'odd'):
        blocking = [[-M.fixedlit(tuple(f), s) for f, s in c['cube']] for c in cases[parity]]
        with Solver(name=SOLVER, bootstrap_with=M.E.cl + blocking) as S:
            res['cover_' + parity + '_holds'] = not any(S.solve(assumptions=M.exact(v)) for v in M.pats if sum(v) >= 2)
            res['cover_' + parity + '_without_FIX_demand_SAT'] = S.solve()                       # control: must be SAT
            res['cover_' + parity + '_FIX=1_SAT'] = any(S.solve(assumptions=M.exact(v)) for v in M.pats if sum(v) == 1)   # control
        need = []
        for i in range(len(cases[parity])):                                                     # control: which cases are needed
            with Solver(name=SOLVER, bootstrap_with=M.E.cl + blocking[:i] + blocking[i + 1:]) as S:
                if any(S.solve(assumptions=M.exact(v)) for v in feas): need.append(i)
        res['needed_' + parity] = need
    M.close(); log(json.dumps(res)); return res

def main():
    cert = json.load(open(sys.argv[2])); out = sys.argv[3]; t0 = time.time()
    inst = [tuple(int(x) for x in s.split(',')) for s in (sys.argv[4] if len(sys.argv) > 4 else '29,16,5;17,9,1;41,22,9').split(';')]
    log = lambda *a: print(*a, flush=True)
    ROWS = [('ym', 'y', 'x'), ('y', 'x', 'xp'), ('tm', 't', 'tp')]; res = {'instances': inst, 'solver': SOLVER, 'fixed': [], 'U': {}, 'cases': {}}
    cases = cert['cases']
    # Lemma F and covers, on many instances including the boundary ones
    for (V, t) in [(9, 5), (11, 6), (11, 5), (11, 7), (13, 8), (15, 10), (15, 11), (17, 9), (29, 16), (41, 22), (41, 37), (41, 5)]:
        r = fixed(V, t, cases, log); res['fixed'].append(r)
        assert r['max_FIX'] == 2 and r['cover_even_holds'] and r['cover_odd_holds'], r
        assert r['patterns_FIX>=2'] == cert['fixed']['patterns FIX>=2 (slots: fan0@t-1, fan1@t-1, fan0@t, fan1@t, t@V-1, t@0, t@1)'], 'patterns differ'
        assert r['cover_even_without_FIX_demand_SAT'] and r['cover_odd_without_FIX_demand_SAT']
    assert len({json.dumps({k: v for k, v in r.items() if k not in ('V', 't')}) for r in res['fixed']}) == 1, 'fixed results differ between instances'
    nent = 0
    for arc in ('1', '2'):
        ref = conv(cert['U'][arc]['tables'])
        for (V, t, sh) in inst:
            s2 = min(sh, len(R.arc_points(V, t, int(arc))) - 2); T, ns = tables(V, t, int(arc), ROWS, [], s2); assert T == ref, ('U differs', arc, V, t)
            assert ns == (2, 3, 2), ns
        res['U'][arc] = {}
        for parity in ('even', 'odd'):
            k0, vals, info = period(ref, parity, 0); c = cert['U'][arc][parity]; assert k0 == c['k0'] and vals == c['bounds'], (arc, parity)
            n0 = 2 if parity == 'even' else 1
            v = ref['L']; exact = True
            for n in range(1, 401):
                if n > 1: v = vm(v, ref['W'])
                exact &= (dot(v, ref['R']) == R.tgt(n))
            res['U'][arc][parity] = {'k0': k0, 'bounds': vals, 'info': info, 'bound(n)==tgt(n) for n=1..400': exact}; assert exact
        nent += len(ref['W']) ** 2 + 2 * len(ref['L']); log('U arc', arc, 'tables equal at', inst, res['U'][arc])
    for parity in ('even', 'odd'):
        res['cases'][parity] = []
        for i, case in enumerate(cases[parity]):
            bits = [tuple(b) for b in case['bits']]; cube = [(tuple(f), s) for f, s in case['cube']]; ref = conv(case['tables']); arc = case['arc']
            for (V, t, sh) in inst:
                s2 = min(sh + i, len(R.arc_points(V, t, arc)) - 2); T, ns = tables(V, t, arc, bits, cube, s2)
                assert T == ref, ('case table differs', parity, i, V, t, s2)
            k0, vals, info = period(ref, parity, 1); c = case['all_lengths']; assert k0 == c['k0'] and vals == c['bounds'], (parity, i, k0, vals)
            ninf = sum(x is None for r in ref['W'] for x in r)
            res['cases'][parity].append({'i': i, 'arc': arc, 'states': len(ref['L']), 'k0': k0, 'bounds': vals, 'info': info, 'neg_inf_W_entries': ninf,
                                         'neg_inf_L': sum(x is None for x in ref['L']), 'neg_inf_R': sum(x is None for x in ref['R'])})
            nent += len(ref['W']) ** 2 + 2 * len(ref['L'])
            log(parity, i, 'arc', arc, 'states', len(ref['L']), 'k0', k0, vals, info, 'sec', round(time.time() - t0, 1))
    res['table_entries'] = nent; res['seconds'] = round(time.time() - t0, 1); json.dump(res, open(out, 'w'), indent=1)
    log('table entries compared:', nent, 'x', len(inst), 'instances | seconds', res['seconds'])
    log('R1: ALL TABLES, COVERS AND PERIOD CHECKS REPRODUCED')
if __name__ == '__main__': main()
