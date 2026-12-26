"""Part D: all monomial modules k[x,y]/I of colength d<=6 (staircases = partitions), N=x, M=y, and the mixed pairs
(N,M)->(aN+bM, cN+eM) for small integers. Exact maxima of la, lb, lc; claim triple excess <= 3, pair excess <= 1."""
import itertools, sympy as sp
def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield []; return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n-k, k): yield [k]+r
def module(part):
    cells = [(i, j) for i, r in enumerate(part) for j in range(r)]  # x^j y^i
    idx = {c: t for t, c in enumerate(cells)}; d = len(cells)
    X = sp.zeros(d, d); Y = sp.zeros(d, d)
    for (i, j), t in idx.items():
        if (i, j+1) in idx: X[idx[(i, j+1)], t] = 1
        if (i+1, j) in idx: Y[idx[(i+1, j)], t] = 1
    return X, Y, d
def maxlen(A, B, d):
    rA = A.rank(); P = sp.eye(d)
    for k in range(d+1):
        if sp.Matrix.vstack(A, P).rank() == rA: return k
        P = P*B
best = (-9, None); bestpair = -9
for d in range(1, 7):
    for part in partitions(d):
        X, Y, _ = module(part)
        for a, b, c, e in itertools.product(range(-1, 3), repeat=4):
            if a*e - b*c == 0: continue
            N, M = a*X + b*Y, c*X + e*Y
            la, lb, lc = maxlen(N, M, d), maxlen(N-M, N, d), maxlen(M, N, d)
            bestpair = max(bestpair, max(la+lb, la+lc, lb+lc) - d)
            if la+lb+lc-d > best[0]: best = (la+lb+lc-d, (part, (a, b, c, e), (la, lb, lc)))
    print(d, 'max triple excess', best, 'max pair excess', bestpair, flush=True)
