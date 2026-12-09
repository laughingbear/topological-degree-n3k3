# common.py -- referee's own primitives, written from the definition in CLAIMS.md (no package code used).
import numpy as np, itertools

def chi(V, idx):
    """sign of det of the 4 vectors V[idx[0]],..,V[idx[3]] (rows of V are vectors in R^4)."""
    return int(np.sign(np.linalg.det(V[list(idx)])))

def sink(V, cell, zero=0):
    """cell = (a,b,c,d) indices into V; returns g in {+1,-1} if the cell is a sink of sign g seen from V[zero], else 0.
    Definition (CLAIMS.md): chi(cell) = g and replacing any ONE of the four entries by A_0, in place, gives -g."""
    g = chi(V, cell)
    if g == 0: return 0
    for a in range(4):
        rep = list(cell); rep[a] = zero
        if chi(V, rep) != -g: return 0
    return g

def gain(A, J, K):
    """w_A(J,K): A = rows A_0..A_{n-1} (n x 4), J, K vectors. Sum over rows i=1..n-2 of the sink sign of (A_i, A_{i+1}, J, K)."""
    n = A.shape[0]
    V = np.vstack([A, J[None, :], K[None, :]])
    return sum(sink(V, (i, i + 1, n, n + 1)) for i in range(1, n - 1))

def row_gains(A, J, K):
    n = A.shape[0]
    V = np.vstack([A, J[None, :], K[None, :]])
    return [sink(V, (i, i + 1, n, n + 1)) for i in range(1, n - 1)]

# ---------- random generators ----------
def rand_vectors(rng, n, kind):
    if kind == 'gauss':
        return rng.standard_normal((n, 4))
    if kind == 'clustered':
        c = rng.standard_normal(4); c /= np.linalg.norm(c)
        return c[None, :] + 0.05 * rng.standard_normal((n, 4))
    if kind == 'flat':  # nearly in a hyperplane
        X = rng.standard_normal((n, 4)); X[:, 3] *= 1e-3
        return X
    if kind == 'sphere':
        X = rng.standard_normal((n, 4)); return X / np.linalg.norm(X, axis=1, keepdims=True)
    raise ValueError(kind)

def in_general_position(V, tol=1e-9):
    for S in itertools.combinations(range(V.shape[0]), 4):
        if abs(np.linalg.det(V[list(S)])) < tol: return False
    return True
