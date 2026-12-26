# B193 own exact geometry code (written from the statements only).
# Points: integer 4-vectors. Orientation chi of 5 points = sign det [[1,p]...].
# Vectors C_v: integer 4-vectors; phi = sign det of 4 vectors.
from itertools import combinations
import random

def det(M):
    """Bareiss fraction-free integer determinant."""
    M = [list(r) for r in M]
    n = len(M); sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            for i in range(k+1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
        prev = M[k][k]
    return sign*M[n-1][n-1]

def sgn(x): return (x > 0) - (x < 0)

def perm_sign_to_sort(seq):
    s = 1; a = list(seq)
    for i in range(len(a)):
        for j in range(i+1, len(a)):
            if a[i] > a[j]: s = -s
    return s

class Config:
    """Points pts[0..n-1] in R^4, all assumed to be corners in general position."""
    def __init__(self, pts):
        self.pts = pts; self.n = len(pts)
        self._chi = {}
    def chi5(self, t):  # t sorted 5-tuple
        r = self._chi.get(t)
        if r is None:
            r = sgn(det([[1]+list(self.pts[i]) for i in t])); self._chi[t] = r
        return r
    def chi(self, seq):  # arbitrary order
        s = tuple(sorted(seq)); return self.chi5(s)*perm_sign_to_sort(seq)
    def general_position(self):
        return all(self.chi5(t) != 0 for t in combinations(range(self.n), 5))
    def facets(self, S):
        """facets of conv(S) as dict sorted 4-tuple -> orientation o (+1 if sorted order is
        positive: chi(f, z) = + for z on the inner side)."""
        S = sorted(S); out = {}
        for f in combinations(S, 4):
            sg = None; ok = True
            for z in S:
                if z in f: continue
                c = self.chi(f+(z,))
                if c == 0: raise ValueError("not general position")
                if sg is None: sg = c
                elif c != sg: ok = False; break
            if ok: out[f] = sg
        return out
    def is_corner_set(self, S):
        F = self.facets(S); used = set(x for f in F for x in f)
        return used == set(S)

def edges_of(F):
    E = {}
    for f in F:
        for e in combinations(f, 2): E[e] = E.get(e, 0) + 1
    return E

class Map:
    def __init__(self, C):
        self.C = C; self._phi = {}
    def phi(self, t):  # sorted 4-tuple
        r = self._phi.get(t)
        if r is None:
            r = sgn(det([self.C[i] for i in t])); self._phi[t] = r
        return r
    def phis(self, seq):
        s = tuple(sorted(seq)); return self.phi(s)*perm_sign_to_sort(seq)

def coeff_signs(Cm, t, u):
    """signs of c_k in u = sum c_k C_k, k in t (sorted 4-tuple), by Cramer; exact."""
    C = Cm.C; D = det([C[i] for i in t]); out = []
    for k in range(4):
        M = [C[i] for i in t]; M = [list(r) for r in M]; M[k] = list(u)
        out.append(sgn(det(M))*sgn(D))
    return out
