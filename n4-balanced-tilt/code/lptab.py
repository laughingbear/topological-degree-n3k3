"""LP table for round 12: kappa = max_b LP(b)/2 with row |x2| <= C*b + c*b^2 (leading order, V=1), plus twoxa row. Float scan + two-line value."""
import sys; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
import numpy as np, io, contextlib
from scipy.optimize import linprog
from lp71 import build, twoxa
def lpval(C, c, bb):
    q = C*bb + c*bb*bb
    def ex(le, ab, sa):
        le({'b': 1}, 0); le({'b': -1}, 0); ab({'x2': 1}, {}, 0)
    names, rows = build([twoxa, ex], False); n = len(names)
    A = np.array([[float(d.get(k, 0)) for k in names] for d, r in rows]); bvec = np.array([float(r) for d, r in rows])
    bvec[-4] = bb; bvec[-3] = -bb; bvec[-2] = q; bvec[-1] = q
    cc = np.zeros(n); cc[0] = -1
    res = linprog(cc, A_ub=A, b_ub=bvec, bounds=[(None, None)]*n, method='highs'); return -res.fun
def kappa(C, c):
    bs = np.linspace(0, 0.5, 2001); v = [lpval(C, c, b) for b in bs]; i = int(np.argmax(v))
    lo, hi = bs[max(0, i-1)], bs[min(len(bs)-1, i+1)]
    for b in np.linspace(lo, hi, 201): v.append(lpval(C, c, b)); bs = np.append(bs, b)
    i = int(np.argmax(v)); return v[i]/2, bs[i]
def twoline(C, c):
    bs = np.linspace(0, 0.5, 200001); L1 = 9/32 - 5*bs/16; L2 = 0.25 + (C-1)*bs/2 + c*bs*bs/2
    m = np.minimum(L1, L2); i = int(np.argmax(m)); return m[i]/2, bs[i]
for C, c, lab in [(3,0,'A45: x2<=3b'), (2,12,'batch 73: 2b+12b^2'), (2,6,'balanced (this window): 2b+6b^2'), (2,0,'pure Y removal: 2b'),
                  (1.5,0,'1.5b'), (1,12,'merged, Y=12b^2'), (1,6,'merged + balanced Y: b+6b^2'), (1,3,'merged, Y=3b^2'), (1,0,'(Z"): b')]:
    k, b = kappa(C, c); k2, b2 = twoline(C, c)
    print(f'{lab:36s} C={C} c={c}: LP kappa={k:.6f} at b={b:.4f}; two-line {k2:.6f} at b={b2:.4f}')
