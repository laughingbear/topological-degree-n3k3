# independent float cross-check of the exact face list on the small set (scipy LP per triple)
import itertools, numpy as np
from scipy.optimize import linprog
import orbit_exact as oe
d = [1,2,3,5,7]; hs = [[1,1,1,1,1],[1,2,1,3,1],[2,1,3,1,1]]; m = 7
pts = [[h[l]*d[l]**i for l in range(5)] for h in hs for i in range(m)]
exact = set()
for t in itertools.combinations(range(len(pts)), 3):
    if oe.face_cone(pts, *t) is not None: exact.add(t)
X = np.array(pts, float); X = X/np.linalg.norm(X, axis=1)[:, None]   # positive scaling keeps faces
lp = set(); margins = []
for t in itertools.combinations(range(len(pts)), 3):
    rest = [i for i in range(len(pts)) if i not in t]
    # variables y (5), s ; maximise s ; y.x_i >= s (rest) ; y.x = 0 (corners) ; sum_rest y.x_i = 1
    c = np.zeros(6); c[5] = -1
    A_ub = np.hstack([-X[rest], np.ones((len(rest), 1))]); b_ub = np.zeros(len(rest))
    A_eq = np.vstack([np.hstack([X[list(t)], np.zeros((3, 1))]), np.append(X[rest].sum(0), 0)]); b_eq = [0, 0, 0, 1]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(None, None)]*6, method='highs')
    s = res.x[5] if res.status == 0 else -1
    margins.append(abs(s))
    if s > 1e-12: lp.add(t)
print("exact faces", len(exact), " LP faces", len(lp), " symmetric difference", len(exact ^ lp), " smallest |margin| seen %.3g" % min(margins))
