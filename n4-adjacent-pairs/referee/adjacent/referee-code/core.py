# Referee's independent exact code, written from CLAIMS.md section 0 only.
# Conventions (section 0): facets {i,i+1,j,j+1}; s{..} = sign det(C_i,C_{i+1},C_j,C_{j+1}), every cyclic edge written (i,i+1 mod V),
# so the closing edge is (V-1,0). Fan (W): slot j of y covers iff the coordinates of -C_{y+1} in the basis
# (C_{y-1},C_j,C_{j+1},C_y) are positive at C_{y-1},C_j,C_{j+1};  w_y = sum_j s{y-1,y,j,j+1}[slot j covers].
# deg C is NOT defined in section 0 ("as in addendum 7"); I use the standard definition
#   deg C = sum over facets G of s(G) * [u in open cone(C_G)]   (u generic)
# and verify numerically that it satisfies (A1) with the fan (W).
import itertools, random, math
import numpy as np
from fractions import Fraction

def perm_sign(t):
    s = 1
    for a in range(len(t)):
        for b in range(a + 1, len(t)):
            if t[a] > t[b]: s = -s
    return s

def idet(rows):
    """exact integer determinant, Laplace expansion, python ints"""
    n = len(rows)
    if n == 1: return rows[0][0]
    if n == 2: return rows[0][0] * rows[1][1] - rows[0][1] * rows[1][0]
    tot = 0
    for c in range(n):
        if rows[0][c] == 0: continue
        minor = [r[:c] + r[c + 1:] for r in rows[1:]]
        tot += (-1) ** c * rows[0][c] * idet(minor)
    return tot

class Map:
    def __init__(self, C):
        self.C = [[int(x) for x in r] for r in C]; self.V = V = len(C)
        self.P = {q: idet([self.C[i] for i in q]) for q in itertools.combinations(range(V), 4)}
        self.ok = all(d != 0 for d in self.P.values())
    def sgn(self, t, N=0):
        """sign det(C'_t0,..,C'_t3) in the twisted map C^(N) (N bitmask); t distinct indices in any order"""
        d = self.P[tuple(sorted(t))]; s = perm_sign(t) * (1 if d > 0 else -1)
        for i in t:
            if N >> i & 1: s = -s
        return s
    # ---- fan (W), literally, by Cramer's rule
    def covers(self, y, j, N=0):
        V = self.V; a, q, j1 = (y - 1) % V, (y + 1) % V, (j + 1) % V
        D = self.sgn((a, j, j1, y), N)
        # -C_{y+1} = cA C_a + cB C_j + cG C_j1 + cD C_y : coefficient = det(basis with that column replaced by -C_{y+1}) / det(basis)
        cA = -self.sgn((q, j, j1, y), N) * D
        cB = -self.sgn((a, q, j1, y), N) * D
        cG = -self.sgn((a, j, q, y), N) * D
        return cA > 0 and cB > 0 and cG > 0
    def slots(self, y): return [(y + i) % self.V for i in range(2, self.V - 2)]      # j = y+2 .. y-3
    def face(self, y, j, N=0):   # s{y-1,y,j,j+1}
        V = self.V; return self.sgn(((y - 1) % V, y, j, (j + 1) % V), N)
    def w(self, y, N=0):
        return sum(self.face(y, j, N) for j in self.slots(y) if self.covers(y, j, N))
    # ---- Lemma M ingredients
    def p(self, y, j, N=0): return self.face(y, j, N)
    def q(self, y, j, N=0): V = self.V; return self.sgn((y, (y + 1) % V, j, (j + 1) % V), N)
    def tau(self, y, k, N=0): V = self.V; return self.sgn(((y - 1) % V, y, k, (y + 1) % V), N)
    def S_order(self, order, N0=0):
        """(A1) along one ordering, in the base map C^(N0)"""
        N = N0; tot = 0
        for u in order: tot += self.w(u, N); N ^= 1 << u
        return tot

def facets(V):
    out = []
    for i in range(V):
        for j in range(i + 2, V):
            if (j + 1) % V != i: out.append((i, i + 1, j, (j + 1) % V))
    return out

# ---- completely separate "raw" implementation (twist the vectors, solve with Fractions) for cross-checks
def fsolve(B, t):
    """solve sum_k x_k B_k = t over Q (B: list of 4 vectors), Gauss-Jordan"""
    n = 4; A = [[Fraction(B[k][r]) for k in range(n)] + [Fraction(t[r])] for r in range(n)]; det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None: return None, 0
        if piv != c: A[c], A[piv] = A[piv], A[c]; det = -det
        det *= A[c][c]; A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0: A[r] = [x - A[r][c] * z for x, z in zip(A[r], A[c])]
    return [A[r][n] for r in range(n)], det
def twist(C, N): return [[-x for x in r] if N >> i & 1 else list(r) for i, r in enumerate(C)]
def raw_w(C, y):
    V = len(C); a, q = (y - 1) % V, (y + 1) % V; tot = 0; t = [-x for x in C[q]]
    for i in range(2, V - 2):
        j, j1 = (y + i) % V, (y + i + 1) % V
        x, _ = fsolve([C[a], C[j], C[j1], C[y]], t)
        _, d = fsolve([C[a], C[y], C[j], C[j1]], t)        # rows (y-1,y,j,j+1)
        if x[0] > 0 and x[1] > 0 and x[2] > 0: tot += 1 if d > 0 else -1
    return tot
def raw_deg(C, u):
    V = len(C); tot = 0
    for G in facets(V):
        x, d = fsolve([C[g] for g in G], u)
        if any(c == 0 for c in x): raise ValueError('u not generic')
        if all(c > 0 for c in x): tot += 1 if d > 0 else -1
    return tot

# ---- all 2^V twists at once (numpy); still the literal definition (W), only the sign bookkeeping is vectorised:
# a determinant changes sign under the twist N iff an odd number of its four rows lie in N.
class Tab:
    def __init__(self, m):
        self.m = m; V = self.V = m.V; n = 1 << V
        self.Ns = np.arange(n, dtype=np.int64); par = np.zeros(n, dtype=np.int8)
        for i in range(V): par ^= ((self.Ns >> i) & 1).astype(np.int8)
        self.PAR = par
        W = np.zeros((V, n), dtype=np.int16)
        for y in range(V):
            a, q = (y - 1) % V, (y + 1) % V
            for j in m.slots(y):
                j1 = (j + 1) % V
                D = self.sarr((a, j, j1, y)); cA = -self.sarr((q, j, j1, y)) * D; cB = -self.sarr((a, q, j1, y)) * D; cG = -self.sarr((a, j, q, y)) * D
                W[y] += self.sarr((a, y, j, j1)) * ((cA > 0) & (cB > 0) & (cG > 0))
        self.W = W
        S = np.zeros(n, dtype=np.int32)            # S[N] = deg C - deg C^(N) via (A1), ordering by increasing vertex
        for u in range(V): S[1 << u: 2 << u] = S[0: 1 << u] + W[u][0: 1 << u]
        self.S = S
    def sarr(self, t):
        mask = 0
        for i in t: mask |= 1 << i
        return (self.m.sgn(t) * (1 - 2 * self.PAR[self.Ns & mask])).astype(np.int8)
    def a1_consistent(self):
        """(A1) for every ordering <=> S[N] = S[N-u] + w_u(C^(N-u)) for every N and u in N"""
        for u in range(self.V):
            has = (self.Ns >> u & 1) == 1; N = self.Ns[has]
            if not np.array_equal(self.S[N], self.S[N ^ (1 << u)] + self.W[u][N ^ (1 << u)]): return False
        return True
    def deg_table(self, u):
        """deg C^(N) for all N from the test-vector definition (exact)"""
        m = self.m; V = self.V; D = np.zeros(1 << V, dtype=np.int32)
        for G in facets(V):
            d = idet([m.C[g] for g in G]); s = 1 if d > 0 else -1; neg = 0; cnt = 0
            for k in range(4):
                num = idet([u if t == k else m.C[G[t]] for t in range(4)])
                if num == 0: raise ValueError('u not generic')
                if (num > 0) != (d > 0): neg |= 1 << G[k]; cnt += 1
            mask = sum(1 << g for g in G)
            D += (s * (-1) ** cnt) * ((self.Ns & mask) == neg)
        return D

# ---- map generators
def gen_random(V, rng, R=30): return [[rng.randint(-R, R) for _ in range(4)] for _ in range(V)]
def gen_curve(V, rng):
    """signed points of the curve (1,t,t^2,t^3), alternating signs with random flips: large link degrees"""
    ts = sorted(rng.sample(range(-20, 21), V)); pf = rng.choice((0.0, 0.15, 0.3))
    return [[(1 if rng.random() >= pf else -1) * (-1) ** i * t ** k + (rng.randint(-1, 1) if k == 0 else 0) for k in range(4)] for i, t in enumerate(ts)]
def gen_trig(V, rng):
    """points of a torus-knot-like closed curve wound several times"""
    a, b = rng.randint(1, V // 2), rng.randint(1, V // 2); off = rng.random()
    out = []
    for i in range(V):
        th = 2 * math.pi * (i + off + rng.uniform(-0.2, 0.2)) / V
        out.append([round(1000 * math.cos(a * th)) + rng.randint(-3, 3), round(1000 * math.sin(a * th)) + rng.randint(-3, 3),
                    round(1000 * math.cos(b * th)) + rng.randint(-3, 3), round(1000 * math.sin(b * th)) + rng.randint(-3, 3)])
    return out
def gen(V, rng):
    while True:
        r = rng.random()
        C = gen_random(V, rng) if r < 0.3 else gen_curve(V, rng) if r < 0.75 else gen_trig(V, rng)
        k = rng.randrange(V); C = C[k:] + C[:k]
        m = Map(C)
        if m.ok: return m

def blocks(X, V):
    X = set(X)
    return sum(1 for x in X if (x - 1) % V not in X) if len(X) < V else 1
def bits(N): return [i for i in range(N.bit_length()) if N >> i & 1]
def mask(it):
    r = 0
    for i in it: r |= 1 << i
    return r
