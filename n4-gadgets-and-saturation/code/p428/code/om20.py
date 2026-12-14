"""ref20 core (own code, batch-20 referee, written from scratch for this review).
Chirotope = Python int mask, bit C(c,3)+C(b,2)+a set  <=>  chi(a,b,c) = -1 (a<b<c)   [the package's hex-mask convention].
Positive 4-set S={a<b<c<d}: the dependency coefficients (Cramer) (chi(bcd), -chi(acd), chi(abd), -chi(abc)) all equal; sigma = that sign.
Crossing pair p=(i,j), 1<=i, i+2<=j<=N-1: S_p = {i-1,i,j-1,j} positive; iota_p = -sigma.
Cells: built in the DUAL picture: for a 6-set T, each positive 4-subset S <-> the complementary pair T\\S; these pairs must form ONE
cycle graph on h vertices (h in 3..6; the hull polygon of the dual configuration); the cell's cyclic order = the edges along that cycle.
Rows: for 4 members at cyclic positions p<q<r<s: coefficients (+1,-1,+1,-1); constraint |row.eta| <= 2 (both signs)."""
import itertools
from fractions import Fraction as Fr
from math import comb

def bit(a, b, c):           # a<b<c
    return comb(c, 3) + comb(b, 2) + a

def sgn3(m, a, b, c):
    """chi of an arbitrary ordered triple of distinct labels."""
    s = 1
    if a > b: a, b = b, a; s = -s
    if b > c: b, c = c, b; s = -s
    if a > b: a, b = b, a; s = -s
    return -s if (m >> bit(a, b, c)) & 1 else s

def Bn(n):
    return sum((j - 1) // 2 for j in range(3, n + 1))   # sum_{j=3..n} ceil((j-2)/2)

def need(U, n):
    return max(0, -(-(U - Bn(n)) // 2))

def pairs(N):
    return [(i, j) for i in range(1, N) for j in range(i + 2, N)]

_BITS4 = {}
def dep_sign(m, S):
    """sigma(S) if S (sorted 4-tuple) is a positive circuit, else 0.
    Cramer coefficients (chi(bcd), -chi(acd), chi(abd), -chi(abc)); with bit = 1 <=> chi = -1 they are all equal iff
    the bits of bcd, abd agree and the bits of acd, abc are their complement."""
    t = _BITS4.get(S)
    if t is None:
        a, b, c, d = S; t = _BITS4[S] = (bit(b, c, d), bit(a, c, d), bit(a, b, d), bit(a, b, c))
    x0 = (m >> t[0]) & 1; x1 = (m >> t[1]) & 1; x2 = (m >> t[2]) & 1; x3 = (m >> t[3]) & 1
    if x0 == x2 and x1 == x3 and x0 != x1: return -1 if x0 else 1
    return 0

def dep_sign_slow(m, S):
    a, b, c, d = S
    lam = (sgn3(m, b, c, d), -sgn3(m, a, c, d), sgn3(m, a, b, d), -sgn3(m, a, b, c))
    return lam[0] if lam[0] == lam[1] == lam[2] == lam[3] else 0

class Struct:
    """all structure of one chirotope needed for the LP."""
    def __init__(self, N, m):
        self.N = N; self.m = m
        self.pos = {}
        for S in itertools.combinations(range(N), 4):
            s = dep_sign(m, S)
            if s: self.pos[S] = s
        self.iota = {}                               # crossing 4-set -> iota
        for (i, j) in pairs(N):
            S = (i - 1, i, j - 1, j)
            if S in self.pos: self.iota[S] = -self.pos[S]
        self.table = sorted((S[1], S[3]) for S in self.iota)
        self.cells = {}                              # 6-set -> cyclic list of member 4-sets
        for T in itertools.combinations(range(N), 6):
            o = cell_order(T, [S for S in itertools.combinations(T, 4) if S in self.pos])
            if o is not None: self.cells[T] = o

def cell_order(T, mem):
    """dual-picture construction; asserts the single-cycle structure. Returns None for an empty cell."""
    if not mem: return None
    k = len(mem)
    assert k in (3, 4, 5, 6), ('cell size', T, k)
    edge = {}
    adj = {}
    for S in mem:
        e = tuple(v for v in T if v not in S); edge[e] = S
        for v in e: adj.setdefault(v, []).append(e)
    assert all(len(es) == 2 for es in adj.values()), ('not a cycle graph', T)
    assert len(adj) == k, ('vertices != edges', T)
    # walk the cycle
    e0 = next(iter(edge)); order = [e0]; v = e0[1]; prev = e0
    while True:
        nxt = [e for e in adj[v] if e != prev][0]
        if nxt == e0: break
        order.append(nxt); v = nxt[0] if nxt[1] == v else nxt[1]; prev = nxt
    assert len(order) == k, ('not ONE cycle', T)
    return [edge[e] for e in order]

def rows(st):
    """list of rows: (6-set, ((S, coef) x 4))."""
    R = []
    for T, c in st.cells.items():
        L = len(c)
        for p, q, r, s in itertools.combinations(range(L), 4):
            R.append((T, ((c[p], 1), (c[q], -1), (c[r], 1), (c[s], -1))))
    return R

def row_valid(st, T, coefs):
    """is this signed 4-row a row (up to sign) of Q(st)?  i.e. the 4 sets are in st's cell of T and alternate along its cyclic order."""
    c = st.cells.get(T)
    if c is None: return False
    pos = {S: k for k, S in enumerate(c)}
    if any(S not in pos for S, _ in coefs): return False
    seq = [w for _, w in sorted(((pos[S], w) for S, w in coefs))]
    return all(seq[k] == -seq[k + 1] for k in range(3))

def cert_bound(st, cert):
    """Lemma-2 bound 2*sum(y) + ||c - sum y a||_1 for the certificate cert = [(T, coefs, y)] (y Fraction > 0), exact; None if a row is invalid."""
    res = {S: Fr(io) for S, io in st.iota.items()}
    tot = Fr(0)
    for T, coefs, y in cert:
        if not row_valid(st, T, coefs): return None
        tot += y
        for S, w in coefs: res[S] = res.get(S, Fr(0)) - y * w
    return 2 * tot + sum(abs(v) for v in res.values())
