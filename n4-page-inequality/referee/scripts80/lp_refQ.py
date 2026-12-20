"""A2: does the refined Lemma Q row improve kappa?  Rows (leading order, V=1):
 S  (A46 balanced Theorem S):  |x2| <= 2b + 6b^2
 R  (refined Lemma Q, reviewer derivation): |x2| <= Smu + (V/4)mu_min + mu_min^2/2 <= 2.5b + 2b^2
 RF (Fable's stated form x <= 1/4 + 3/4 b + 2b^2  <=> x2 <= 2.5b + 4b^2)
LP(b) = max x s.t. A44 rows + |x2-2x|<=a + b fixed + |x2| <= q(b). Also an explicit 'both rows' LP with mu_min as variable."""
import sys; sys.path.insert(0,'/home/claude/w15/lib')
import io, contextlib, numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    from lp71 import build, twoxa
from scipy.optimize import linprog
def lpval(q, bb):
    def ex(le, ab, sa):
        le({'b': 1}, 0); le({'b': -1}, 0); ab({'x2': 1}, {}, 0)
    names, rows = build([twoxa, ex], False); n = len(names)
    A = np.array([[float(d.get(k, 0)) for k in names] for d, r in rows]); bvec = np.array([float(r) for d, r in rows])
    bvec[-4] = bb; bvec[-3] = -bb; bvec[-2] = q; bvec[-1] = q
    c = np.zeros(n); c[0] = -1
    res = linprog(c, A_ub=A, b_ub=bvec, bounds=[(None, None)]*n, method='highs'); return -res.fun
qS = lambda b: 2*b + 6*b*b
qR = lambda b: 2.5*b + 2*b*b
qRF = lambda b: 2.5*b + 4*b*b
bs = np.concatenate([np.linspace(0, 0.5, 2001), np.linspace(0.030, 0.038, 801)])
for lab, q in [('S only', qS), ('R only', qR), ('RF only', qRF), ('min(S,R)', lambda b: min(qS(b), qR(b))), ('min(S,RF)', lambda b: min(qS(b), qRF(b)))]:
    v = [lpval(q(b), b) for b in bs]; i = int(np.argmax(v))
    print(f'{lab:10s} kappa = {v[i]/2:.7f} at b = {bs[i]:.5f}')
print('target (497-5sqrt265)/3072 =', (497-5*265**0.5)/3072)
# region where R row is tighter than S: 2.5b+2b^2 < 2b+6b^2  <=> b > 1/8
print('LP(b=1/8) with S row:', lpval(qS(0.125), 0.125)/2, ' (far below 0.1353, so the R-advantage region is irrelevant)')
# mixed per-half option: one half Theorem S (3/4 mu^2 per half), other refined (V/8 mu + 1/4 mu^2): x2 <= Smu + 3/4mu^2 + (1/8)mu + 1/4 mu^2, mu=2b
qM = lambda b: 2*b + 0.75*(2*b)**2 + (2*b)/8 + 0.25*(2*b)**2
v = [lpval(min(qS(b), qM(b)), b) for b in bs]; i = int(np.argmax(v)); print('mixed halves: kappa =', v[i]/2, 'at', bs[i])
