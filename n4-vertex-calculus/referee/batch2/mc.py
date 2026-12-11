"""Monte-Carlo cone measures (vectorised over all facets) and the row quantities R_e^+, X, pair sums."""
import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import facets, rows, facet_index

class MC:
    def __init__(self, V, nsamp=20000, seed=0):
        self.V = V; self.F = facets(V); self.fi = facet_index(V)
        self.ROWS = np.array([[self.fi[frozenset(t)] for t in r] for r in rows(V)])
        self.h = (V - 2) // 2
        self.U = np.random.default_rng(seed).standard_normal((nsamp, 4))
        self.idx = np.array([list(t) for t in self.F])
    def measures(self, C):
        M = C[self.idx]                          # (F,4,4) rows = generators
        inv = np.linalg.inv(np.transpose(M, (0, 2, 1)))   # inv(M^T): lam = inv @ u
        lam = np.einsum('fjk,nk->fnj', inv, self.U)        # (F,N,4)
        mu = (lam > 0).all(2).mean(1)
        s = np.sign(np.linalg.det(M))
        return mu, s
    def rowplus(self, C):
        mu, s = self.measures(C); mup = np.where(s > 0, mu, 0.0)
        return mup[self.ROWS].sum(1), s, mu
    def X(self, C):
        R, s, mu = self.rowplus(C); return np.maximum(0, R - self.h / 2).sum(), R, s
    def pairsum(self, C):
        """max over DISJOINT polygon edges e,e' (no common vertex) of R_e^+ + R_e'^+"""
        R, s, mu = self.rowplus(C); V = self.V; best = -1; arg = None
        for i in range(V):
            for j in range(i + 2, V):
                if i == 0 and j == V - 1: continue
                if R[i] + R[j] > best: best = R[i] + R[j]; arg = (i, j)
        return best, arg, R, s
    def tworows(self, C):
        R, s, mu = self.rowplus(C); V = self.V; best = -1; arg = None
        for i in range(V):
            for j in range(i + 2, V):
                if i == 0 and j == V - 1: continue
                if min(R[i], R[j]) > best: best = min(R[i], R[j]); arg = (i, j)
        return best, arg, R, s
