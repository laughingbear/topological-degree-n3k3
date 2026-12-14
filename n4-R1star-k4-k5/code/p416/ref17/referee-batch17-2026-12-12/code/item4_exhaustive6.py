"""Item 4 extra (OWN): exhaustive check at N = 6 over ALL uniform rank-3 chirotopes on 6 labels (2^20 sign vectors filtered by the
3-term Grassmann-Pluecker relations; every generic 6-vector path has one of them, and every one is realisable).
For each chirotope, by brute force over the variables that matter (crossing pairs of the path and of every minor), with the edge rule
on the one cell (a cyclic subsequence of a <= 2-change cycle has <= 2 changes, and conversely any such pattern extends):
  D2 = max_eta min_l D2_l  vs n - 2 = 3  (V2);   D1 = max_eta min_l D_l vs c_5 = 2  (V1);   Phi_edge, Phi_H vs k^2 = 4.
usage: python3 item4_exhaustive6.py LOG"""
import sys, os, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
import numpy as np
out = open(sys.argv[1], 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
N = 6; TR = list(itertools.combinations(range(N), 3)); TI = {t: q for q, t in enumerate(TR)}
def tri(a, b, c):
    t = [a, b, c]; s = 1
    for i in range(3):
        for j in range(2 - i):
            if t[j] > t[j + 1]: t[j], t[j + 1] = t[j + 1], t[j]; s = -s
    return TI[tuple(t)], s
t0 = time.time()
M = np.arange(1 << 20, dtype=np.int64)
S = np.empty((1 << 20, 20), dtype=np.int8)
for q in range(20): S[:, q] = np.where((M >> q) & 1, 1, -1)
ok = np.ones(1 << 20, dtype=bool)
for x in range(N):
    oth = [y for y in range(N) if y != x]
    for y1, y2, y3, y4 in itertools.combinations(oth, 4):
        terms = []
        for (a, b, sgn_) in ((tri(x, y1, y2), tri(x, y3, y4), 1), (tri(x, y1, y3), tri(x, y2, y4), -1), (tri(x, y1, y4), tri(x, y2, y3), 1)):
            terms.append(sgn_ * a[1] * b[1] * S[:, a[0]] * S[:, b[0]])
        ok &= ~((terms[0] == terms[1]) & (terms[1] == terms[2]))
idx = np.nonzero(ok)[0]
P('uniform rank-3 chirotopes on 6 labels: %d (of 2^20), %.1f s' % (len(idx), time.time() - t0))
cn = lambda n: (n - 1) // 2
worst = dict(D2=-99, D1=-99, edge=-99, H=-99); cnt = dict(D2=0, D1=0)
for c in idx:
    chi = Chi(N, {t: int(S[c, q]) for q, t in enumerate(TR)})
    pos = chi.positive(); H, _ = crossing(chi)
    full = list(range(N))
    F1 = []; F2 = []
    for l in range(N):
        Hm, _ = crossing(chi, full[:l] + full[l + 1:]); D = dict(H)
        for Sx, io in Hm.items(): D[Sx] = D.get(Sx, 0) - io
        F1.append(D)
    for l in range(N - 1):
        Hm, _ = crossing(chi, full[:l] + full[l + 2:]); D = dict(H)
        for Sx, io in Hm.items(): D[Sx] = D.get(Sx, 0) - io
        F2.append(D)
    var = sorted(set(H) | set().union(*[set(D) for D in F1 + F2]))
    cyc = cell_cycle(chi, tuple(range(6)), pos)
    sub = [Sx for Sx in cyc if Sx in var]
    best = dict(D2=None, D1=None, edge=None)
    for bits in range(1 << len(var)):
        eta = {Sx: (1 if bits >> q & 1 else -1) for q, Sx in enumerate(var)}
        if sub and changes([eta[Sx] for Sx in sub]) > 2: continue
        d2 = min(sum(v * eta[Sx] for Sx, v in D.items()) for D in F2)
        d1 = min(sum(v * eta[Sx] for Sx, v in D.items()) for D in F1)
        X = sum(H[Sx] * eta[Sx] for Sx in H)
        for key, val in (('D2', d2), ('D1', d1), ('edge', X)):
            if best[key] is None or val > best[key]: best[key] = val
    worst['D2'] = max(worst['D2'], best['D2'] - (N - 3)); worst['D1'] = max(worst['D1'], best['D1'] - cn(N - 1))
    worst['edge'] = max(worst['edge'], best['edge'] - 4)
    cells = H_cells(chi, H); vH = phiH_exact(H, cells)[0] if H else 0
    worst['H'] = max(worst['H'], vH - 4)
    cnt['D2'] += best['D2'] == N - 3; cnt['D1'] += best['D1'] == cn(N - 1)
P('N = 6, all chirotopes: max (D2 - (n-2)) = %d [(V2) %s; equality on %d]; max (D1 - c_n) = %d [(V1) %s; equality on %d]; max (Phi_edge - k^2) = %d; max (Phi_H - k^2) = %d; %.0f s'
  % (worst['D2'], 'HOLDS' if worst['D2'] <= 0 else 'FAILS', cnt['D2'], worst['D1'], 'HOLDS' if worst['D1'] <= 0 else 'FAILS', cnt['D1'], worst['edge'], worst['H'], time.time() - t0))
