"""Referee batch 10 -- own library.  No project code is imported (no reflib8, no p37x scripts).

Conventions taken from CLAIMS section 0 only:
  labels 0..N-1, N = 2k+2; pair (i, j), 1 <= i, i+2 <= j <= N-1; S_ij = {i-1, i, j-1, j}.
  A 4-set {a<b<c<d} is crossing iff its linear dependence has one sign; by Cramer the dependence is
      det(b,c,d) g_a - det(a,c,d) g_b + det(a,b,d) g_c - det(a,b,c) g_d = 0.
  iota_ij = -chi(i, j-1, j).  Facets are named by their complement 4-set Q (a frozenset / bitmask).
  Face with label set T (6 labels): edge {u,v} of T is a facet iff T - {u,v} is crossing.
  4-term relation on a cycle e_0..e_{m-1}: |x_i - x_j + x_k - x_l| <= 2 for i<j<k<l (cyclic order).
Exactness: chirotopes are sign tables (ints); one-cycle LPs are evaluated as max over the EXACT vertex set of the polytope
  P_m = {x in [-1,1]^m : all 4-term relations}, computed once by exhaustive vertex enumeration with exact verification.
"""
import itertools, collections, json, os
from fractions import Fraction as Fr
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

# ----------------------------------------------------------------------------- signs and chirotopes
def sgn(x):
    return (x > 0) - (x < 0)

def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))

def perm_parity(seq):
    s = 1
    seq = list(seq)
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s

class Chi:
    """uniform rank-3 sign function on labels 0..N-1, stored on sorted triples"""
    def __init__(self, N, table):
        self.N = N
        self.t = table                      # dict sorted triple -> +-1

    @classmethod
    def from_coords(cls, g):
        gq = [tuple(Fr(x) for x in v) for v in g]          # floats are exact rationals: exact determinants
        N = len(gq)
        t = {}
        for a, b, c in itertools.combinations(range(N), 3):
            s = sgn(det3(gq[a], gq[b], gq[c]))
            if s == 0:
                raise ValueError('non-generic triple %s' % ((a, b, c),))
            t[(a, b, c)] = s
        return cls(N, t)

    @classmethod
    def from_list(cls, N, lst):
        return cls(N, {tr: int(v) for tr, v in zip(itertools.combinations(range(N), 3), lst)})

    def __call__(self, a, b, c):
        return perm_parity((a, b, c)) * self.t[tuple(sorted((a, b, c)))]

    def restrict(self, T):
        """chirotope on positions 0..5 of the ordered label list T"""
        return Chi(len(T), {(i, j, l): self(T[i], T[j], T[l]) for i, j, l in itertools.combinations(range(len(T)), 3)})

def crossing(chi, Q):
    a, b, c, d = sorted(Q)
    s = (chi(b, c, d), -chi(a, c, d), chi(a, b, d), -chi(a, b, c))
    return s[0] == s[1] == s[2] == s[3]

# ----------------------------------------------------------------------------- 6-label chirotopes, own enumeration
TRI6 = list(itertools.combinations(range(6), 3))
TIX6 = {t: i for i, t in enumerate(TRI6)}

def gp3_ok(vec):
    """vec: 20 signs on TRI6.  Uniform rank-3 chirotope test by all 3-term Grassmann-Pluecker relations, written over
    ORDERED quadruples (all 24 orders of every 4-set, every pivot) -- redundant on purpose, independent of the authors' form."""
    def c(a, b, d):
        return perm_parity((a, b, d)) * vec[TIX6[tuple(sorted((a, b, d)))]]
    for x in range(6):
        rest = [u for u in range(6) if u != x]
        for a, b, cc, d in itertools.permutations(rest, 4):
            t = (c(x, a, b) * c(x, cc, d), -c(x, a, cc) * c(x, b, d), c(x, a, d) * c(x, b, cc))
            if t[0] == t[1] == t[2]:
                return False
    return True

def enumerate_chirotopes6():
    """all sign vectors on 20 triples passing gp3_ok.  Vectorised pre-filter (one GP form), then the slow full test."""
    M = 1 << 20
    X = (1 - 2 * ((np.arange(M, dtype=np.uint32)[:, None] >> np.arange(20, dtype=np.uint32)) & 1)).astype(np.int8)
    def col(a, b, d):
        return perm_parity((a, b, d)) * X[:, TIX6[tuple(sorted((a, b, d)))]]
    ok = np.ones(M, dtype=bool)
    for x in range(6):
        rest = [u for u in range(6) if u != x]
        for a, b, cc, d in itertools.permutations(rest, 4):
            if not (a < b and cc < d and a < cc):   # pre-filter on a canonical subset; full test below
                continue
            t1 = col(x, a, b) * col(x, cc, d); t2 = -col(x, a, cc) * col(x, b, d); t3 = col(x, a, d) * col(x, b, cc)
            ok &= ~((t1 == t2) & (t2 == t3))
    cand = X[ok]
    out = [tuple(int(v) for v in row) for row in cand if gp3_ok(row)]
    return out

def realised_closure(nsamp=4000, seed=1):
    """sign vectors of random real 6-vector configurations, closed under relabelling (S_6) and reorientation (Z_2^6)"""
    rng = np.random.default_rng(seed)
    seen = set()
    for _ in range(nsamp):
        g = [tuple(Fr(float(x)) for x in rng.normal(size=3)) for _ in range(6)]
        seen.add(tuple(sgn(det3(g[a], g[b], g[c])) for a, b, c in TRI6))
    perms = list(itertools.permutations(range(6)))
    signs = list(itertools.product((1, -1), repeat=6))
    clos = set(); norbits = 0
    for v in seen:                      # the group S_6 x Z_2^6 acts; the orbit of v is closed, no recursion needed
        if v in clos:
            continue
        norbits += 1
        def c(a, b, d):
            return perm_parity((a, b, d)) * v[TIX6[tuple(sorted((a, b, d)))]]
        for p in perms:
            w = tuple(c(p[a], p[b], p[d]) for a, b, d in TRI6)
            for e in signs:
                clos.add(tuple(w[i] * e[a] * e[b] * e[d] for i, (a, b, d) in enumerate(TRI6)))
    return seen, clos, norbits

# ----------------------------------------------------------------------------- cycles
def order_cycle(edges):
    """edges: list of 2-tuples.  Returns them in cyclic order; raises unless they form exactly one simple cycle."""
    if not edges:
        return []
    deg = collections.Counter(v for e in edges for v in e)
    if any(d != 2 for d in deg.values()):
        raise ValueError('not 2-regular: %s' % (edges,))
    left = list(edges); cyc = [left.pop(0)]
    end = cyc[0][1]
    while left:
        nxt = [e for e in left if end in e]
        if not nxt:
            break
        e = nxt[0]; left.remove(e); cyc.append(e)
        end = e[0] if e[1] == end else e[1]
    if left or end != cyc[0][0]:
        raise ValueError('more than one cycle: %s' % (edges,))
    return cyc

def face_cycle6(chi6):
    """cycle of the 6-label chirotope chi6 (positions 0..5) as list of sorted edge tuples in cyclic order"""
    edges = [(u, v) for u, v in itertools.combinations(range(6), 2)
             if crossing(chi6, [x for x in range(6) if x not in (u, v)])]
    return [tuple(sorted(e)) for e in order_cycle(edges)]

# ----------------------------------------------------------------------------- exact one-cycle polytopes
def relations(m):
    rows = []
    for sub in itertools.combinations(range(m), 4):
        r = [0] * m
        for p, s in enumerate(sub):
            r[s] = (-1) ** p
        rows.append(r)
    return rows

def constraints(m):
    A, b = [], []
    for i in range(m):
        r = [0] * m; r[i] = 1; A.append(r); b.append(1)
        r = [0] * m; r[i] = -1; A.append(r); b.append(1)
    for r in relations(m):
        A.append(r); b.append(2)
        A.append([-x for x in r]); b.append(2)
    return A, b

def exact_vertices(m, chunk=200000):
    """all vertices of P_m, exact (Fractions).  Every m-subset of constraints is tried (float solve as a locator), every
    candidate is rounded (denominators <= Hadamard bound) and re-verified exactly: feasible, m tight, tight rows of rank m."""
    A, b = constraints(m)
    A_np = np.array(A, dtype=float); b_np = np.array(b, dtype=float)
    nC = len(A)
    bound = int(np.ceil(np.prod([np.sqrt(sum(x * x for x in r)) for r in sorted(A, key=lambda r: -sum(abs(x) for x in r))[:m]])))
    cands = set()
    combos = itertools.combinations(range(nC), m)
    while True:
        blk = list(itertools.islice(combos, chunk))
        if not blk:
            break
        idx = np.array(blk)
        Ms = A_np[idx]; rhs = b_np[idx]
        d = np.linalg.det(Ms)
        good = np.abs(d) > 0.5                      # integer matrices: det is an integer
        if not good.any():
            continue
        xs = np.linalg.solve(Ms[good], rhs[good][..., None])[..., 0]
        feas = np.all(A_np @ xs.T <= b_np[:, None] + 1e-7, axis=0)
        for x in xs[feas]:
            cands.add(tuple(Fr(float(v)).limit_denominator(bound) for v in x))
    verts = []
    for x in cands:
        if not all(sum(Fr(a) * xi for a, xi in zip(r, x)) <= bb for r, bb in zip(A, b)):
            continue
        tight = [r for r, bb in zip(A, b) if sum(Fr(a) * xi for a, xi in zip(r, x)) == bb]
        if exact_rank(tight) == m:
            verts.append(x)
    return sorted(verts)

def exact_rank(rows):
    M = [[Fr(v) for v in r] for r in rows]
    rk = 0; ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[rk])]
        rk += 1
    return rk

_VCACHE = {}
def vertices(m):
    """exact vertex list of P_m (cached on disk in vertsN.json next to this file)"""
    if m in _VCACHE:
        return _VCACHE[m]
    fn = os.path.join(HERE, 'verts%d.json' % m)
    if os.path.exists(fn):
        V = [tuple(Fr(s) for s in v) for v in json.load(open(fn))]
    else:
        V = exact_vertices(m) if m > 0 else [()]
        json.dump([[str(x) for x in v] for v in V], open(fn, 'w'))
    _VCACHE[m] = V
    return V

_LPCACHE = {}
def cycle_lp(w):
    """exact max of sum w_i x_i over P_m (m = len(w)), w rational (memoised on the weight tuple)"""
    key = tuple(Fr(x) for x in w)
    if key not in _LPCACHE:
        _LPCACHE[key] = _cycle_lp(key)
    return _LPCACHE[key]

def _cycle_lp(w):
    m = len(w)
    if m == 0:
        return Fr(0)
    return max(sum(Fr(wi) * xi for wi, xi in zip(w, v)) for v in vertices(m))

def interval_formula(w):
    m = len(w); best = 0
    for i in range(m):
        for L in range(1, m + 1):
            best = max(best, sum(w[(i + r) % m] for r in range(L)))
    return 2 * best - sum(w)

# ----------------------------------------------------------------------------- the grid (CLAIMS section 0 only)
def T_of(a, b):
    return (a - 1, a, a + 1, b - 1, b, b + 1)

def windows(k):
    return [(2 * s - 1, 2 * s + 2) for s in range(1, k)]                     # W(s), s = 1..k-1

def blocks(k):
    return [(2 * s - 1, 2 * t) for s in range(1, k + 1) for t in range(s + 2, k + 1)]

def face_name(f):
    a, b = f
    if b - a == 3:
        return ('W', (a + 1) // 2)
    return ('B', ((a + 1) // 2, b // 2))

def Sset(i, j):
    return frozenset((i - 1, i, j - 1, j))

def X_set(s, t):
    return frozenset({2 * s, 2 * t - 1, 2 * t, 2 * t + 1})

def Y_set(s, t):
    return frozenset({2 * s - 2, 2 * s - 1, 2 * s, 2 * t + 1})

# block edge dictionary (positions t0..t5 of T(2s-1, 2t)), derived in the report from S_ij and the X/Y definitions
BLOCK_H = {(2, 5): 'ab', (2, 3): 'ab1', (0, 5): 'a1b', (0, 3): 'a1b1'}
BLOCK_PORT = {(0, 1): ('Xlo', 'lo', 'X'), (1, 2): ('Xup', 'up', 'X'), (3, 4): ('Ylo', 'lo', 'Y'), (4, 5): ('Yup', 'up', 'Y')}
WIN_H = {(4, 5): 'Sl', (2, 5): 'a3', (2, 3): 'a4', (0, 5): 'b3', (0, 3): 'b4', (0, 1): 'Su'}
WIN_PORT = {(1, 2): ('Xup', 'up', 'X'), (3, 4): ('Ylo', 'lo', 'Y')}

def iota6(chi6, e, T):
    """iota of the H-facet on edge e of the face with ordered labels T: the pair (i,j) with S_ij = T - e,
    iota = -chi(i, j-1, j) written in positions"""
    Q = sorted(x for x in range(6) if x not in e)       # positions of S_ij, sorted: (i-1, i, j-1, j)
    i, jm1, j = Q[1], Q[2], Q[3]
    assert T[Q[0]] + 1 == T[Q[1]] and T[Q[2]] + 1 == T[Q[3]] and T[Q[3]] - T[Q[1]] >= 2
    return -chi6(i, jm1, j)

def face_data6(chi6, kind):
    """abstract data of one face from its 6-label chirotope (positions 0..5 = t0..t5).
    Returns dict(cycle, H={edge: (name, iota)}, ports=[edge...], DX, DY)."""
    cyc = face_cycle6(chi6)
    T = (0, 1, 2, 10, 11, 12) if kind == 'B' else (0, 1, 2, 3, 4, 5)    # only consecutiveness matters for iota6
    Hd = BLOCK_H if kind == 'B' else WIN_H
    Pd = BLOCK_PORT if kind == 'B' else WIN_PORT
    H = {e: (Hd[e], iota6(chi6, e, T)) for e in cyc if e in Hd}
    ports = [e for e in cyc if e in Pd]
    return dict(cycle=cyc, H=H, ports=ports, DX=chi6(3, 4, 5), DY=chi6(0, 1, 2))
