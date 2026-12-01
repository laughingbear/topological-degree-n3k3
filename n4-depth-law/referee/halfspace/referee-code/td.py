# Referee's independent implementation of CLAIMS.md section 0 (exact integer arithmetic).
# Nothing here is taken from the authors' code/ directory.
import itertools, random
import numpy as np

def det2(a, b, c, d):
    return a * d - b * c

def det4(M):
    """Exact determinant of (...,4,4) integer array (int64 or object) by Laplace expansion along rows 0,1 / 2,3."""
    r0, r1, r2, r3 = M[..., 0, :], M[..., 1, :], M[..., 2, :], M[..., 3, :]
    tot = 0
    cols = [0, 1, 2, 3]
    for (i, j) in itertools.combinations(cols, 2):
        k, l = [c for c in cols if c not in (i, j)]
        sgn = (-1) ** (i + j + 0 + 1)          # rows 0,1 (sum 1), cols i,j
        top = r0[..., i] * r1[..., j] - r0[..., j] * r1[..., i]
        bot = r2[..., k] * r3[..., l] - r2[..., l] * r3[..., k]
        tot = tot + sgn * top * bot
    return tot

def facets(V):
    """Gale facets of C(V,4) as ORDERED 4-tuples (i, i+1, j, j+1), indices mod V, i<j, the two cyclic edges disjoint."""
    out = []
    for i in range(V):
        for j in range(i + 1, V):
            e1 = {i, (i + 1) % V}; e2 = {j, (j + 1) % V}
            if e1 & e2: continue
            out.append((i, (i + 1) % V, j, (j + 1) % V))
    assert len(out) == V * (V - 3) // 2
    return out

class Map:
    """A vertex map on C(V,4). C: V x 4 integers. dtype object => arbitrary precision; int64 OK for |entries| <~ 3000."""
    def __init__(self, C, big=None):
        C = [[int(x) for x in row] for row in C]
        mx = max(abs(x) for row in C for x in row)
        if big is None: big = mx > 3000
        self.big = big
        self.dt = object if big else np.int64
        self.C = np.array(C, dtype=self.dt)
        self.V = len(C)
        self.b = (self.V - 3) // 2
        self.F = facets(self.V)
        self.FA = np.array(self.F)
        self.M = self.C[self.FA]                       # (F,4,4) rows = C_i, C_{i+1}, C_j, C_{j+1}
        self.D = det4(self.M)
        assert all(int(d) != 0 for d in self.D), "degenerate facet"
        self.s = np.array([1 if int(d) > 0 else -1 for d in self.D])
        self.Fsets = [frozenset(G) for G in self.F]
        self.faces = set()
        for G in self.F:
            for r in (1, 2, 3, 4):
                for T in itertools.combinations(sorted(G), r): self.faces.add(T)
        self.contains = {}                              # T -> boolean mask of facets containing T

    def all_minors_nonzero(self):
        for S in itertools.combinations(range(self.V), 4):
            if int(det4(self.C[list(S)])) == 0: return False
        return True

    def coeff_signs(self, u):
        """e[f,k] = sign of the coordinate of u on the k-th vector of facet f (Cramer). Raises if u not generic."""
        u = np.array([int(x) for x in u], dtype=self.dt)
        e = np.zeros((len(self.F), 4), dtype=int)
        for k in range(4):
            Mk = self.M.copy(); Mk[:, k, :] = u
            N = det4(Mk)
            sg = np.array([(int(n) > 0) - (int(n) < 0) for n in N])
            if (sg == 0).any(): raise ValueError("u not generic")
            e[:, k] = sg * self.s
        return e

    def rand_u(self, rng, R=997):
        while True:
            u = [rng.randint(-R, R) for _ in range(4)]
            try:
                return u, self.coeff_signs(u)
            except ValueError:
                continue

    def nk(self, e):
        neg = (e < 0).sum(1)
        return [int(self.s[neg == k].sum()) for k in range(5)]

    def deg(self, rng, e=None):
        if e is None: _, e = self.rand_u(rng)
        return int(self.s[(e > 0).all(1)].sum())

    def mask(self, T):
        T = tuple(sorted(T))
        if T not in self.contains:
            self.contains[T] = np.array([set(T) <= G for G in self.Fsets])
        return self.contains[T]

    def w(self, T, rng=None, e=None):
        """Link degree w_T = sum_{G contains T} s_G [P_G(u) subset of T]; fresh random u unless e given."""
        T = tuple(sorted(T))
        if len(T) == 4:
            return int(self.s[self.Fsets.index(frozenset(T))])
        if e is None: _, e = self.rand_u(rng)
        inT = np.isin(self.FA, T)
        ok = self.mask(T) & ((e > 0) | inT).all(1)
        return int(self.s[ok].sum())

    def S(self, U, rng, wcache=None):
        """S(U) = sum over nonempty faces T inside U of (-1)^(|T|-1) w_T, every w_T from its OWN random u."""
        tot = 0
        for r in (1, 2, 3, 4):
            for T in itertools.combinations(sorted(U), r):
                if T in self.faces:
                    if wcache is not None:
                        if T not in wcache: wcache[T] = self.w(T, rng)
                        wt = wcache[T]
                    else:
                        wt = self.w(T, rng)
                    tot += (-1) ** (r - 1) * wt
        return tot

    def twist(self, U):
        C = self.C.copy()
        for x in U: C[x] = -C[x]
        return Map(C.tolist(), big=self.big)

    def delete(self, x):
        C = [row for i, row in enumerate(self.C.tolist()) if i != x]
        return Map(C, big=self.big)

def cross4(a, b, c):
    """Integer normal vector l with l.a = l.b = l.c = 0 (generalised cross product)."""
    M = [list(map(int, a)), list(map(int, b)), list(map(int, c))]
    out = []
    for k in range(4):
        m = [[row[j] for j in range(4) if j != k] for row in M]
        d = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
             - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
             + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
        out.append((-1) ** k * d)
    return out

def dot(l, x): return sum(int(a) * int(b) for a, b in zip(l, x))

def cyc_int(V, scale=10**6):
    """Integer approximation of the cyclic map C_i = (-1)^i (cos t, sin t, cos 3t, sin 3t), t = pi i / V."""
    import math
    return [[int(round(scale * (-1) ** i * c)) for c in (math.cos(math.pi * i / V), math.sin(math.pi * i / V),
            math.cos(3 * math.pi * i / V), math.sin(3 * math.pi * i / V))] for i in range(V)]

def rand_map(V, rng, R=999):
    while True:
        C = [[rng.randint(-R, R) for _ in range(4)] for _ in range(V)]
        try:
            m = Map(C)
        except AssertionError:
            continue
        if m.all_minors_nonzero(): return m
