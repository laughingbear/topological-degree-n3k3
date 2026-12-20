# Exact certificate: max x over b in [0,1/2] of LP(b, q(b)), q(b) = min(b, 6 b^2), rows |x2| <= 2b + q.
import numpy as np, sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
from fractions import Fraction as F
from scipy.optimize import linprog
from lp71 import build, twoxa, rref_solve
BBAR = 'bbar'; QBAR = 'qbar'
def rows_param():
    # parametric rows: we encode rhs as dict over symbols {1, bbar, qbar}
    def ex(le, ab, sa):
        le({'b': 1}, 0); le({'b': -1}, 0)           # placeholders, rhs patched: b <= bbar, -b <= -bbar
        ab({'x2': 1}, {'b': 2}, 0)                  # |x2| <= 2b + qbar  (rhs patched)
    names, rows = build([twoxa, ex], False)
    R = []
    nb = len(rows)
    for i, (d, r) in enumerate(rows):
        R.append((d, {'1': F(r)}))
    # patch the last 4 rows
    R[nb-4] = (R[nb-4][0], {BBAR: F(1)}); R[nb-3] = (R[nb-3][0], {BBAR: F(-1)})
    R[nb-2] = (R[nb-2][0], {QBAR: F(1)}); R[nb-1] = (R[nb-1][0], {QBAR: F(1)})
    return names, R
names, R = rows_param(); n = len(names)
A = np.array([[float(d.get(k, 0)) for k in names] for d, r in R])
def rhs(r, bb, qq): return r.get('1', 0) + r.get(BBAR, 0)*bb + r.get(QBAR, 0)*qq
def q(b): return min(b, 6*b*b)
def cert(bb, qq):
    bvec = np.array([float(rhs(r, bb, qq)) for d, r in R]); c = np.zeros(n); c[0] = -1
    res = linprog(c, A_ub=A, b_ub=bvec, bounds=[(None, None)]*n, method='highs')
    assert res.status == 0, res.message
    y = -res.ineqlin.marginals; S = [i for i in range(len(R)) if y[i] > 1e-9]
    M = [[F(R[i][0].get(k, 0)) for i in S] + [F(1 if k == 'x' else 0)] for k in names]
    ys = rref_solve(M, len(S))
    assert all(v >= 0 for v in ys), 'neg dual'
    # exact check of yA = e_x
    for k in names:
        assert sum(ys[t]*F(R[S[t]][0].get(k, 0)) for t in range(len(S))) == (1 if k == 'x' else 0)
    U = {}
    for t, i in enumerate(S):
        for s, v in R[i][1].items(): U[s] = U.get(s, 0) + ys[t]*v
    return -res.fun, U, [(ys[t], S[t]) for t in range(len(S))]
def Uval(U, bb): return U.get('1', 0) + U.get(BBAR, 0)*bb + U.get(QBAR, 0)*q(bb)
if __name__ == '__main__':
    import math
    bstar = (math.sqrt(265) - 13) / 96
    xstar = 9/32 - 5*bstar/16
    pts = set([F(k, 768) for k in range(0, 385)] + [F(1, 6)])
    lo = F(int(bstar*10**6) - 1000, 10**6)
    pts |= set(lo + F(k, 10**6) for k in range(0, 2001))
    pts = sorted(p for p in pts if 0 <= p <= F(1, 2))
    worst = F(0)
    for i in range(len(pts) - 1):
        b0, b1 = pts[i], pts[i+1]; mid = (b0 + b1)/2
        val, U, _ = cert(mid, q(mid))
        assert U.get(QBAR, 0) >= 0
        m = max(Uval(U, b0), Uval(U, b1))
        if m > worst: worst = m; wloc = (b0, b1, U)
    print('intervals', len(pts)-1)
    print('rigorous max over [0,1/2] of LP bound (x/V^2):', float(worst), ' exact', worst)
    print('two-line value x*/V^2 = (497-5 sqrt265)/1536 =', xstar, ' kappa* =', xstar/2)
    print('gap rigorous - x*:', float(worst) - xstar, ' at', float(wloc[0]), float(wloc[1]))
    print('certificate there U =', wloc[2])
