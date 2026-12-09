
# reflib.py -- referee's own primitives (numpy only). Written from the definitions in CLAIMS.md, not from the package code.
import numpy as np, itertools
def sgn_det(*vs):
    """sign of det of the 4 row vectors (broadcast over leading axes)"""
    return np.sign(np.linalg.det(np.stack(np.broadcast_arrays(*vs), axis=-2)))
def sink(A0, Ai, Ai1, J, K):
    """signed sink of cell (Ai, Ai1, J, K) w.r.t. A0: g if chi = g and each in-place substitution of A0 gives -g, else 0"""
    g = sgn_det(Ai, Ai1, J, K)
    ok = (sgn_det(A0, Ai1, J, K) == -g) & (sgn_det(Ai, A0, J, K) == -g) & (sgn_det(Ai, Ai1, A0, K) == -g) & (sgn_det(Ai, Ai1, J, A0) == -g)
    return (g * ok).astype(int)
def pierce(u, v, w, x, y):
    """signed piercing of the spherical triangle cone(u,v,w) by the arc x->y (cone(x,y)); direct 4x4 solve:
       y = a u + b v + c w + d x ; piercing iff a,b,c > 0 and d < 0 (then a u + b v + c w = y + (-d) x); sign = sign det(u,v,w,y)"""
    M = np.stack(np.broadcast_arrays(u, v, w, x), axis=-1)          # columns u v w x
    yy = np.broadcast_to(y, M.shape[:-1])
    co = np.linalg.solve(M, yy[..., None])[..., 0]
    hit = (co[..., 0] > 0) & (co[..., 1] > 0) & (co[..., 2] > 0) & (co[..., 3] < 0)
    return (hit * sgn_det(u, v, w, y)).astype(int)
def incone(T, x):
    """[x in open cone of the 4 rows of T]"""
    co = np.linalg.solve(np.swapaxes(T, -1, -2), np.broadcast_to(x, T.shape[:-1])[..., None])[..., 0]
    return np.all(co > 0, axis=-1).astype(int)
def gain(P, J, K, rows=None):
    """column gain w(J,K) for base P (n x 4), rows 1..n-2"""
    n = len(P); rows = rows or range(1, n - 1)
    return sum(sink(P[0], P[i], P[i + 1], J, K) for i in rows)
def joindeg(A, B, p):
    """degree at p of the join map A*B -> S^3, (a,b) -> positive combinations:  sum over edge pairs of
       chi(A_i,A_i+1,B_q,B_q+1) [p in cone(A_i,A_i+1,B_q,B_q+1)].  Uses no sinks and no fans."""
    n, m = len(A), len(B); tot = 0
    for i in range(n):
        for q in range(m):
            T = np.array([A[i], A[(i + 1) % n], B[q], B[(q + 1) % m]])
            if np.all(np.linalg.solve(T.T, p) > 0): tot += int(np.sign(np.linalg.det(T)))
    return tot
def joindeg_batch(A, B, p):
    """A: (R,n,4), B: (R,m,4), p: (R,4) -> (R,) join degree"""
    n, m = A.shape[1], B.shape[1]
    Ai = A[:, :, None, :]; Ai1 = np.roll(A, -1, 1)[:, :, None, :]; Bq = B[:, None, :, :]; Bq1 = np.roll(B, -1, 1)[:, None, :, :]
    T = np.stack(np.broadcast_arrays(Ai, Ai1, Bq, Bq1), axis=-1)       # columns
    co = np.linalg.solve(T, np.broadcast_to(p[:, None, None, :], T.shape[:-1])[..., None])[..., 0]
    return (np.all(co > 0, -1) * np.sign(np.linalg.det(T))).sum((1, 2)).astype(int)
def lk_fanA(A, Bm):
    """intersection number of the fan of A from apex A_0 (triangles (A0,Ai,Ai+1)) with the closed polygon Bm."""
    n, m = len(A), len(Bm); tot = 0
    for i in range(1, n - 1):
        for q in range(m):
            tot += int(pierce(A[0], A[i], A[i + 1], Bm[q], Bm[(q + 1) % m]))
    return tot
