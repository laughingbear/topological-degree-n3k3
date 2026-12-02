"""Referee's own exact toolkit for maps on C(V,4).  Written from the definitions in the published addenda,
without looking at verify/exact.py or pat.py while writing.  Integer arithmetic only.

deg C   = sum_G s_G [u in open cone of C_G]        (u generic)
w_y(C)  = sum_{G ∋ y} s_G [coordinates of u in basis C_G positive except possibly at y]
S(U)    = deg C - deg C^(U)
Slot model (Lemma M) is checked against the coordinate definition in check_lemma_M().
"""
import itertools, random
from fractions import Fraction

def facets(V):
    out = []
    for i in range(V):
        for j in range(i + 2, V):
            if (j + 1) % V == i:
                continue
            out.append((i, (i + 1) % V, j, (j + 1) % V))
    return out

def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))

def det(M):
    """exact integer determinant; 4x4 by cofactor expansion (pure ints), else Fraction elimination"""
    n = len(M)
    if n == 4:
        a, b, c, d = M
        tot = 0
        for k in range(4):
            mb = [b[i] for i in range(4) if i != k]; mc = [c[i] for i in range(4) if i != k]; md = [d[i] for i in range(4) if i != k]
            tot += (-1) ** k * a[k] * det3(mb, mc, md)
        return int(tot)
    A = [[Fraction(x) for x in row] for row in M]
    d = Fraction(1)
    for c in range(n):
        p = None
        for r in range(c, n):
            if A[r][c] != 0:
                p = r
                break
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                for k in range(c, n):
                    A[r][k] -= f * A[c][k]
    assert d.denominator == 1
    return int(d)

def sgn(x):
    return (x > 0) - (x < 0)

class Map:
    def __init__(self, C):
        self.C = [tuple(int(v) for v in c) for c in C]
        self.V = len(self.C)
        self.F = facets(self.V)
        self.sdet = {}
        for S in itertools.combinations(range(self.V), 4):
            d = det([self.C[k] for k in S])
            if d == 0:
                raise ValueError("zero minor")
            self.sdet[S] = sgn(d)

    def sign(self, *T):
        """sign det(C_T0, ..., C_T3) with rows in the given order (indices mod V)"""
        T = [t % self.V for t in T]
        s = 1
        for i in range(4):
            for j in range(i + 1, 4):
                if T[i] > T[j]:
                    s = -s
        return s * self.sdet[tuple(sorted(T))]

    def coords_signs(self, G, u):
        """signs of the coordinates of u in the basis (C_g for g in G), by Cramer."""
        D = det([self.C[g] for g in G])
        out = []
        for t in range(4):
            rows = [list(self.C[g]) for g in G]
            rows[t] = list(u)
            Dk = det(rows)
            if Dk == 0:
                raise ValueError("not generic")
            out.append(sgn(Dk) * sgn(D))
        return out

    def generic(self, rng):
        while True:
            u = tuple(rng.randint(-10**9, 10**9) for _ in range(4))
            try:
                P = {G: self.coords_signs(G, u) for G in self.F}
                return u, P
            except ValueError:
                pass

    def deg(self, rng=None, P=None):
        if P is None:
            _, P = self.generic(rng)
        return sum(self.sign(*G) for G in self.F if all(c > 0 for c in P[G]))

    def w(self, y, rng=None, P=None):
        if P is None:
            _, P = self.generic(rng)
        tot = 0
        for G in self.F:
            if y in G:
                cs = P[G]
                if all(c > 0 for t, c in enumerate(cs) if G[t] != y):
                    tot += self.sign(*G)
        return tot

    def negate(self, N):
        N = set(k % self.V for k in N)
        return Map([tuple(-v for v in c) if k in N else c for k, c in enumerate(self.C)])

    def S(self, U, rng):
        return self.deg(rng) - self.negate(U).deg(rng)

    # ---- slot model (Lemma M) ----
    def fan_signs(self, y):
        """p_j, q_j for slots j = y+2..y-3 and tau_k for k = y+2..y-2, of the fan of y (apex y-1, direction -C_{y+1})."""
        V = self.V
        p = {}; q = {}; tau = {}
        for i in range(2, V - 1):
            j = (y + i) % V; j1 = (y + i + 1) % V
            tau[j] = self.sign(y - 1, y, j, y + 1)
            if i <= V - 3:
                p[j] = self.sign(y - 1, y, j, j1)
                q[j] = self.sign(y, y + 1, j, j1)
        return p, q, tau

    def slot_covers_coord(self, y, j):
        """'covers' by the coordinate definition: coords of -C_{y+1} in basis (C_{y-1}, C_j, C_{j+1}, C_y) positive at the first three"""
        V = self.V
        G = ((y - 1) % V, j % V, (j + 1) % V, y % V)
        u = tuple(-v for v in self.C[(y + 1) % V])
        cs = self.coords_signs(G, u)
        return all(c > 0 for c in cs[:3])

    def w_slots(self, y):
        """w_y via the slot model: sum over covering slots of p_j"""
        V = self.V
        p, q, tau = self.fan_signs(y)
        tot = 0
        for j in p:
            j1 = (j + 1) % V
            if p[j] == q[j] == tau[j1] == -tau[j]:
                tot += p[j]
        return tot

def random_map(V, rng, R=40):
    while True:
        C = [tuple(rng.randint(-R, R) for _ in range(4)) for _ in range(V)]
        try:
            return Map(C)
        except ValueError:
            pass

def random_lifted(V, rng, R=40, U=()):
    U = set(k % V for k in U)
    while True:
        P = [tuple(rng.randint(-R, R) for _ in range(3)) for _ in range(V)]
        C = [tuple(-v for v in (*p, 1)) if k in U else (*p, 1) for k, p in enumerate(P)]
        try:
            return Map(C)
        except ValueError:
            pass

def halfspace_sets(M):
    """All half-space sets U of the map M (exists l: l>0 on U, l<=0 off U), by extreme rays:
    every such U is the strict positive side of a hyperplane through 3 vectors plus a subset of those 3."""
    V = M.V
    out = set()
    for T in itertools.combinations(range(V), 3):
        # normal l to C_T: l(x) = det(C_T0, C_T1, C_T2, x)
        vals = {}
        for k in range(V):
            if k in T:
                continue
            vals[k] = sgn(det([M.C[T[0]], M.C[T[1]], M.C[T[2]], M.C[k]]))
            assert vals[k] != 0
        for sgn_ in (1, -1):
            pos = frozenset(k for k, v in vals.items() if v * sgn_ > 0)
            for r in range(4):
                for Sx in itertools.combinations(T, r):
                    out.add(pos | frozenset(Sx))
    return out

def is_halfspace_set_lp(M, U):
    """independent check via Motzkin/Gordan: U half-space set iff no alpha>=0 (nonzero), beta>=0 with
    sum_U alpha C_u = sum_{not U} beta C_k.  Uses scipy LP."""
    import numpy as np
    from scipy.optimize import linprog
    V = M.V
    U = set(U)
    # variables: l in R^4; maximize t s.t. l.C_u >= t (u in U), l.C_k <= 0 (k not in U), t <= 1
    A = []; b = []
    for k in range(V):
        c = M.C[k]
        if k in U:
            A.append([-x for x in c] + [1]); b.append(0)   # -l.c + t <= 0
        else:
            A.append(list(c) + [0]); b.append(0)           # l.c <= 0
    res = linprog(c=[0, 0, 0, 0, -1], A_ub=np.array(A, float), b_ub=np.array(b, float),
                  bounds=[(-1, 1)] * 4 + [(None, 1)], method='highs')
    return res.status == 0 and -res.fun > 1e-9

def check_lemma_M(M):
    """Lemma M on every slot of every vertex; also w_y by definition == w_y by slots."""
    rng = random.Random(0)
    _, P = M.generic(rng)
    V = M.V
    for y in range(V):
        p, q, tau = M.fan_signs(y)
        for j in p:
            cov = M.slot_covers_coord(y, j)
            pred = (p[j] == q[j] == tau[(j + 1) % V] == -tau[j])
            if cov != pred:
                return False, ('lemma M', y, j)
        if M.w(y, P=P) != M.w_slots(y):
            return False, ('w', y)
    return True, None
