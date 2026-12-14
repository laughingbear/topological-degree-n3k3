
"""t2.py -- P437 T2: is the all-iota pattern realised by real heights on the given integer vectors?
usage: python3 t2.py   (reads data/p435_vectors.jsonl and the addendum vectors in item1_cex.py)
truly free  <=>  exists h with every crossing 4x4 determinant det((g,h)_{i-1},(g,h)_i,(g,h)_{j-1},(g,h)_j) > 0 (h -> -h gives < 0).
Float LP (HiGHS) proposes; the verdict is exact: integer h with all determinants > 0, or an exact Gordan certificate."""
import sys, json, os, ast, re, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib22 as R
HERE = os.path.dirname(os.path.abspath(__file__))

def det4(M):
    def d3(a, b, c): return R.det3i(a, b, c)
    tot = 0
    for r in range(4):
        rows = [M[x][:3] for x in range(4) if x != r]
        tot += (-1) ** (r + 3) * M[r][3] * d3(*rows)
    return tot

def nullspace_T(rows):
    """exact: all c with sum_k c_k rows[k] = 0 (Fractions); returns basis list"""
    m = len(rows); n = len(rows[0])
    A = [[Fr(rows[k][x]) for k in range(m)] for x in range(n)]        # n equations, m unknowns
    piv = []; r = 0
    for col in range(m):
        p = next((i for i in range(r, n) if A[i][col] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; pv = A[r][col]; A[r] = [v / pv for v in A[r]]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col]; A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(col); r += 1
        if r == n: break
    free = [c for c in range(m) if c not in piv]; basis = []
    for fc in free:
        v = [Fr(0)] * m; v[fc] = Fr(1)
        for i, pc in enumerate(piv): v[pc] = -A[i][fc]
        basis.append(v)
    return basis

inst = []
for line in open(HERE + '/data/p435_vectors.jsonl'):
    r = json.loads(line); inst.append(('p435', int(r['mask'], 16), r['int_vectors']))
src = open(HERE + '/item1_cex.py').read()
k = src.index('VEC[0x2b416ac5a4a9b4ac346ea] = '); seg = src[k + len('VEC[0x2b416ac5a4a9b4ac346ea] = '):]
depth = 0; end = None
for pos, chh in enumerate(seg):
    if chh == '(': depth += 1
    if chh == ')':
        depth -= 1
        if depth == 0: end = pos + 1; break
name, G9 = ast.literal_eval(seg[:end]); inst.append(('addendum Cmax N=9', 0x2b416ac5a4a9b4ac346ea, G9))

for srcname, mask, G in inst:
    N = len(G); chv, zero = R.vectors_to_chi(G); chm = R.mask_to_chi(N, mask)
    same = all(chv[t] == chm[t] for t in chv) or all(chv[t] == -chm[t] for t in chv)
    C = R.Chiro(N, chv, cells=False)
    forms = []                                   # (pair, S, coef dict): det4 = sum coef[x] h_x
    for p, S in sorted(C.pairs.items()):
        a, b, c, d = S
        lam = (R.det3i(G[b], G[c], G[d]), -R.det3i(G[a], G[c], G[d]), R.det3i(G[a], G[b], G[d]), -R.det3i(G[a], G[b], G[c]))
        assert all(v > 0 for v in lam) or all(v < 0 for v in lam)
        forms.append((p, S, {a: -lam[0], b: -lam[1], c: -lam[2], d: -lam[3]}))
    U = len(forms)
    # LP: max t, A h >= t (rows normalised), |h| <= 1, t <= 1
    A = np.zeros((U, N + 1)); 
    for r_, (p, S, cf) in enumerate(forms):
        s = max(abs(v) for v in cf.values())
        for x, v in cf.items(): A[r_, x] = -v / s
        A[r_, N] = 1.0
    cobj = np.zeros(N + 1); cobj[N] = -1
    res = linprog(cobj, A_ub=A, b_ub=np.zeros(U), bounds=[(-1, 1)] * N + [(None, 1)], method='highs')
    t = -res.fun if res.status == 0 else None
    out = {'src': srcname, 'N': N, 'mask': hex(mask), 'vectors_give_mask': same, 'zero_dets': zero, 'U': U, 'float_margin': t}
    verdict = 'undecided'
    if t is not None and t > 1e-9:
        for K in (10 ** 3, 10 ** 5, 10 ** 7, 10 ** 9):
            h = [int(round(float(v) * K)) for v in res.x[:N]]
            dets = [det4([list(G[x]) + [h[x]] for x in S]) for p, S, cf in forms]
            lin = [sum(cf[x] * h[x] for x in S) for p, S, cf in forms]
            assert dets == lin, 'expansion formula disagrees with the direct 4x4 determinant'
            if all(v > 0 for v in dets):
                verdict = 'TRULY FREE (exact integer heights, all %d crossing determinants > 0)' % U
                out['h'] = h; out['min_det'] = min(dets); out['K'] = K; break
    else:
        # Gordan: y >= 0, sum y = 1, sum_S y_S coef_S = 0
        M = np.zeros((N, U))
        for r_, (p, S, cf) in enumerate(forms):
            s = max(abs(v) for v in cf.values())
            for x, v in cf.items(): M[x, r_] = v / s
        rg = linprog(np.zeros(U), A_eq=np.vstack([M, np.ones((1, U))]), b_eq=np.concatenate([np.zeros(N), [1.0]]), bounds=[(0, None)] * U, method='highs-ds')
        if rg.status == 0:
            supp = [r_ for r_ in range(U) if rg.x[r_] > 1e-9]
            rows = [[forms[r_][2].get(x, 0) for x in range(N)] for r_ in supp]
            ns = nullspace_T(rows)
            for v in ns:
                if all(c > 0 for c in v) or all(c < 0 for c in v):
                    cc = [abs(c) for c in v]
                    assert all(sum(cc[k_] * rows[k_][x] for k_ in range(len(rows))) == 0 for x in range(N))
                    verdict = 'NOT truly free on these vectors (exact Gordan certificate, support %d)' % len(supp)
                    out['gordan_pairs'] = [forms[r_][0] for r_ in supp]; out['gordan_weights'] = [str(c) for c in cc]; break
    out['verdict'] = verdict
    print(json.dumps(out), flush=True)
