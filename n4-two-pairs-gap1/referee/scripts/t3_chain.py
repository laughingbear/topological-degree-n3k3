# t3_chain.py -- referee's own max-plus chain (own encoder ref.py, own tables, own period check), for
#   Lemma F (FIX <= 2), Lemma U (ARC <= 2m, row bits, no cube, control 2m-1), and cases of the two covers
#   (cube + FIX >= LEVEL  =>  ARC <= 2m - LEVEL for every even m >= 4).
# Tables are built at labels V (default 23, step edge j = 10: neither is a choice of the proof, which used V = 21/25 and j = 7).
# Usage: python3 t3_chain.py out.json solver V j  lemmas | cases LEVEL file idx,idx,...|all | invariance
import sys, json, time, itertools
import ref
U = ref.U_DEFAULT
NEG = None

class Model:
    def __init__(self, V, free, edge, solver, level=None, cube=()):
        self.V = V; I = self.I = ref.Inst(V); F = I.F; assert not set(free) & F
        I.relations(F | set(free))
        fixedges = [V - 1, 0, 1, 2, 3, 4]
        self.fix = [I.slot(u, j) for u in U for j in ref.fan_edges(V, u) if j in fixedges]; assert len(self.fix) == 10
        self.sl = [] if edge is None else [I.slot(u, edge) for u in U if edge in ref.fan_edges(V, u)]
        if edge is not None: assert {edge, (edge + 1) % V} <= F | set(free)
        self.base = [I.br(tuple(sorted(x % V for x in f))) * s for f, s in cube]
        geF, _ = I.counter(self.fix); self.geF = geF
        if level is not None: self.base += geF(level)
        if self.sl: self.ge, _ = I.counter(self.sl)
        self.S = ref.make(I.cnf, solver)
    def bits(self, bits, p, q):
        return [self.I.br(tuple(sorted([x % self.V for x in t] + [p]))) * (1 if (q >> i) & 1 else -1) for i, t in enumerate(bits)]
    def weight(self):
        return sum(int(self.S.model[p]) - int(self.S.model[m]) for p, m in self.sl)
    def maxw(self, assume):
        a = self.base + list(assume)
        if not self.S.solve(a): return NEG
        w = self.weight()
        while True:
            g = self.ge(w + 1)
            if g is None or not self.S.solve(a + g): return w
            w2 = self.weight(); assert w2 >= w + 1; w = w2

def tables(V, j, bits, solver, level=None, cube=()):
    n = 1 << len(bits)
    ML = Model(V, (6,), 5, solver, level, cube); L = {q: w for q in range(n) for w in [ML.maxw(ML.bits(bits, 6, q))] if w is not NEG}
    MR = Model(V, (V - 2,), V - 2, solver, level, cube); R = {q: w for q in range(n) for w in [MR.maxw(MR.bits(bits, V - 2, q))] if w is not NEG}
    assert 6 <= j and j + 1 <= V - 2
    M = Model(V, (j, j + 1), j, solver, level, cube)
    fl = [q for q in range(n) if M.S.solve(M.base + M.bits(bits, j, q))]; fr = [r for r in range(n) if M.S.solve(M.base + M.bits(bits, j + 1, r))]
    W = {}
    for q in fl:
        for r in fr:
            w = M.maxw(M.bits(bits, j, q) + M.bits(bits, j + 1, r))
            if w is not NEG: W[(q, r)] = w
    return L, W, R, (len(ML.sl), len(M.sl), len(MR.sl))

def mul(v, W):
    o = {}
    for (q, r), w in W.items():
        if q in v and (r not in o or v[q] + w > o[r]): o[r] = v[q] + w
    return o
def dot(v, R):
    c = [v[q] + R[q] for q in v if q in R]; return max(c) if c else None

def prove(L, W, R, short, nmax_report=24, kmax=60):
    """chain bound B(n) = L (x) W^(n-1) (x) R for n free points.  Proves B(n) <= 2n - short for every even n >= 4:
    v_k = L (x) W^(3+2k); B(4+2k) = v_k . R.  If supp(v_(k+1)) is inside supp(v_k) and v_(k+1) <= v_k + 4 there, then (monotone
    max-plus product) v_(k'+1) <= v_k' + 4 for all k' >= k, so B grows by at most 4 per two points from n = 4 + 2k on."""
    v = L
    for _ in range(3): v = mul(v, W)
    seq = []; k0 = None; ok = True; k = 0
    while k < kmax:
        n = 4 + 2 * k; B = dot(v, R); seq.append([n, B, 2 * n - short])
        if B is not None and B > 2 * n - short: ok = False; break
        w = mul(mul(v, W), W)
        if k0 is None and all(q in v and w[q] <= v[q] + 4 for q in w): k0 = k
        if k0 is not None and n >= nmax_report: break
        v = w; k += 1
    return {'ok': ok and k0 is not None, 'k0': k0, 'bounds_n_B_target': seq}

if __name__ == '__main__':
    out, solver, V, j, mode = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]; t0 = time.time()
    ROWS = [(-1, 0, 1), (0, 1, 2), (2, 3, 4), (3, 4, 5)]; res = {'V': V, 'j': j, 'solver': solver, 'mode': mode}
    if mode == 'lemmas':
        M = Model(V, (), None, solver); f = 10
        while not M.S.solve(M.geF(f)): f -= 1
        res['F7_max'] = f
        L, W, R, ns = tables(V, j, ROWS, solver); res['slots_L_W_R'] = ns
        res['U_2m'] = prove(L, W, R, 0); res['control_2m_minus_1'] = prove(L, W, R, 1)['ok']
        res['control_level1_no_cube'] = prove(*tables(V, j, ROWS, solver, level=1)[:3], 1)['ok']
        res['control_level2_no_cube'] = prove(*tables(V, j, ROWS, solver, level=2)[:3], 2)['ok']
        res['W_max_entry'] = max(W.values()); res['states'] = [len(L), len(R)]
    elif mode == 'invariance':
        base = tables(V, j, ROWS, solver); cmp = {}
        for (V2, j2) in ((11, 7), (11, 8), (13, 6), (21, 7), (25, 7), (31, 20), (41, 38)):
            cmp['%d,%d' % (V2, j2)] = (tables(V2, j2, ROWS, solver) == base)
        res['tables_equal_to_base'] = cmp
    else:
        LEVEL = int(sys.argv[6]); cases = json.load(open(sys.argv[7]))['cases']
        idx = range(len(cases)) if sys.argv[8] == 'all' else [int(x) for x in sys.argv[8].split(',')]
        res['LEVEL'] = LEVEL; res['cases'] = []
        for i in idx:
            c = cases[i]; t1 = time.time(); cube = [(tuple(f), s) for f, s in c['cube']]; bits = [tuple(t) for t in c['bits']]
            L, W, R, ns = tables(V, j, bits, solver, level=LEVEL, cube=cube); pr = prove(L, W, R, LEVEL)
            ctl = prove(L, W, R, LEVEL + 1)['ok']                     # control: one unit more should (mostly) fail
            r = {'i': i, 'ncube': len(cube), 'nbits': len(bits), 'ok': pr['ok'], 'k0': pr['k0'], 'B4': pr['bounds_n_B_target'][0][1],
                 'bounds': [x[1] for x in pr['bounds_n_B_target']], 'stronger_also_ok': ctl, 'states': [len(L), len(R)], 'sec': round(time.time() - t1, 1)}
            res['cases'].append(r); print(json.dumps(r), flush=True)
        res['n_ok'] = sum(r['ok'] for r in res['cases']); res['n'] = len(res['cases'])
    res['sec'] = round(time.time() - t0, 1); json.dump(res, open(out, 'w'), indent=1); print(json.dumps({k: v for k, v in res.items() if k != 'cases'}))
