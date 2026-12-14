"""Batch-17 referee core (own code; nothing imported from the package).

Everything combinatorial is computed from the chirotope chi(a,b,c) = sign det(g_a, g_b, g_c) (a<b<c), so the same functions work for
real configurations (chi from exact Fraction determinants) and for abstract uniform rank-3 chirotopes (item 9).

Conventions (CLAIMS section 0):
  * a 4-set S = (a<b<c<d) is POSITIVE iff its Cramer vector (chi(bcd), -chi(acd), chi(abd), -chi(abc)) has one sign;
    sigma_S := that sign; alpha_S := sigma_S * Cramer (> 0).
  * a crossing pair of the path through the labels vs (increasing) is a pair of arcs (i, j), i+2 <= j, whose domino 4-set
    S = (vs[i-1], vs[i], vs[j-1], vs[j]) is positive; iota = -sigma_S = -chi(vs[i], vs[j-1], vs[j]).
  * the cell of a 6-set T: its positive 4-subsets, cyclically ordered, consecutive ones sharing 3 labels.
"""
import itertools, json, os, glob
from fractions import Fraction as Fr

# ---------------------------------------------------------------- input
def parse_coord(z):
    if isinstance(z, str):
        if 'x' in z or 'p' in z: return Fr(float.fromhex(z))
        return Fr(z)
    return Fr(float(z))

def parse_g(g):
    return [tuple(parse_coord(z) for z in row) for row in g]

def load_list(path):
    """list of path dicts (each with 'g') from a samples file or a single-path file"""
    d = json.load(open(path))
    if isinstance(d, dict): d = [d]
    return d

def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))

def sgn(x): return (x > 0) - (x < 0)

# ---------------------------------------------------------------- chirotope
class Chi:
    """uniform rank-3 chirotope on labels 0..N-1; tab[(a,b,c)] for a<b<c"""
    def __init__(self, N, tab):
        self.N = N; self.tab = tab
        self._pos = None
    @classmethod
    def from_G(cls, G):
        N = len(G); tab = {}
        for a, b, c in itertools.combinations(range(N), 3):
            s = sgn(det3(G[a], G[b], G[c]))
            if s == 0: raise ValueError('non-generic triple %s' % ((a, b, c),))
            tab[(a, b, c)] = s
        ch = cls(N, tab); ch.G = G; return ch
    def __call__(self, a, b, c):
        # arbitrary order
        t = [a, b, c]; s = 1
        for i in range(3):
            for j in range(2 - i):
                if t[j] > t[j + 1]: t[j], t[j + 1] = t[j + 1], t[j]; s = -s
        return s * self.tab[tuple(t)]
    def sigma(self, S):
        """S sorted 4-tuple -> sigma (+1/-1) if positive else 0"""
        a, b, c, d = S
        v = (self.tab[(b, c, d)], -self.tab[(a, c, d)], self.tab[(a, b, d)], -self.tab[(a, b, c)])
        if v[0] == v[1] == v[2] == v[3]: return v[0]
        return 0
    def cramer_signs(self, S):
        a, b, c, d = S
        return (self.tab[(b, c, d)], -self.tab[(a, c, d)], self.tab[(a, b, d)], -self.tab[(a, b, c)])
    def positive(self):
        if self._pos is None:
            self._pos = {S: s for S in itertools.combinations(range(self.N), 4) for s in [self.sigma(S)] if s}
        return self._pos

def crossing(chi, vs=None):
    """crossing pairs of the path through labels vs (default: all): dict S -> iota, and dict (i,j) (arc indices in vs) -> S"""
    if vs is None: vs = list(range(chi.N))
    H = {}; arcs = {}
    for i in range(1, len(vs)):
        for j in range(i + 2, len(vs)):
            S = (vs[i - 1], vs[i], vs[j - 1], vs[j])
            s = chi.sigma(S)
            if s:
                H[S] = -s; arcs[(i, j)] = S
    return H, arcs

def cell_cycle(chi, T, pos=None):
    """cyclic order of the positive 4-subsets of the 6-set T (sorted tuple), built from the 'share 3 labels' graph.
    Raises if the graph is not a single cycle. Returns [] if T has no positive 4-subset."""
    if pos is None: pos = chi.positive()
    subs = [S for S in itertools.combinations(T, 4) if S in pos]
    if not subs: return []
    nb = {S: [R for R in subs if R != S and len(set(S) & set(R)) == 3] for S in subs}
    if len(subs) == 1: raise AssertionError('single positive 4-subset in %s' % (T,))
    if any(len(v) != 2 for v in nb.values()): raise AssertionError('not 2-regular at %s: %s' % (T, {S: len(v) for S, v in nb.items()}))
    order = [subs[0]]; prev = None; cur = subs[0]
    while True:
        cand = [R for R in nb[cur] if R != prev]
        nxt = cand[0]
        if nxt == order[0]: break
        order.append(nxt); prev, cur = cur, nxt
        if len(order) > len(subs): raise AssertionError('runaway at %s' % (T,))
    if len(order) != len(subs): raise AssertionError('more than one cycle at %s' % (T,))
    return order

def all_cells(chi):
    pos = chi.positive(); out = {}
    for T in itertools.combinations(range(chi.N), 6):
        c = cell_cycle(chi, T, pos)
        if c: out[T] = c
    return out

def changes(seq):
    """number of sign changes around a cyclic +-1 sequence"""
    m = len(seq)
    return sum(seq[t] != seq[(t + 1) % m] for t in range(m))

# ---------------------------------------------------------------- the H-cells (6-sets with >= 4 crossing pairs)
def H_cells(chi, H=None, all_sets=False):
    """list of (T, [crossing 4-sets of T in the cell's cyclic order]) for 6-sets T holding >= 4 crossing pairs.
    Candidates: unions of two crossing 4-sets that share 2 labels (any 6-set with >= 4 crossing pairs contains such a union);
    with all_sets=True every 6-set is scanned instead (used to validate the candidate rule)."""
    if H is None: H, _ = crossing(chi)
    pos = chi.positive()
    if all_sets:
        cand = itertools.combinations(range(chi.N), 6)
    else:
        cand = set(); Hl = list(H)
        for x in range(len(Hl)):
            for y in range(x + 1, len(Hl)):
                u = set(Hl[x]) | set(Hl[y])
                if len(u) == 6: cand.add(tuple(sorted(u)))
        cand = sorted(cand)
    out = []
    for T in cand:
        inT = [S for S in itertools.combinations(T, 4) if S in H]
        if len(inT) < 4: continue
        cyc = cell_cycle(chi, T, pos)
        out.append((T, [S for S in cyc if S in H]))
    return out

def shape(T):
    """run lengths of the sorted 6-set T, e.g. (3,3), (4,2), (2,4), (6)"""
    runs = []; cur = 1
    for a, b in zip(T, T[1:]):
        if b == a + 1: cur += 1
        else: runs.append(cur); cur = 1
    runs.append(cur); return tuple(runs)

# ---------------------------------------------------------------- Phi_H via the C branch and bound
HERE = os.path.dirname(os.path.abspath(__file__))
def phiH_exact(H, cells, timeout=None, bin_name='phiH'):
    """exact Phi_H by the C program (iterative deepening on the number of flips m = iota*eta = -1).
    Returns (Phi_H, eta dict) with eta verified here in Python."""
    import subprocess
    Ss = sorted(H); ix = {S: q for q, S in enumerate(Ss)}
    lines = ['%d %d' % (len(Ss), len(cells)), ' '.join(str(H[S]) for S in Ss)]
    for T, cyc in cells:
        lines.append(' '.join([str(len(cyc))] + [str(ix[S]) for S in cyc]))
    exe = os.path.join(HERE, bin_name)
    r = subprocess.run([exe], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=timeout)
    toks = r.stdout.split()
    assert toks and toks[0] == 'D', r.stdout + r.stderr
    d = int(toks[1]); flips = set(int(x) for x in toks[3:3 + int(toks[2])])
    eta = {S: (-H[S] if q in flips else H[S]) for q, S in enumerate(Ss)}
    ok = all(changes([eta[S] for S in cyc]) <= 2 for T, cyc in cells)
    assert ok, 'C witness fails the cells'
    val = sum(H[S] * eta[S] for S in Ss)
    assert val == len(Ss) - 2 * d
    return val, eta, int(toks[3 + int(toks[2]) + 1]) if len(toks) > 3 + int(toks[2]) + 1 else None

# ---------------------------------------------------------------- Theorem C (own construction from its definition)
def thmC_G(k):
    """planar path at vertex 0 of the cyclic polytope on the trigonometric curve c_i = (-1)^i (cos t, sin t, cos 3t, sin 3t),
    t = pi i / V, V = 2k + 3: the other V - 1 points projected to the orthogonal complement of c_0, in an orthonormal basis
    (orientation irrelevant for every Phi).  Exact signs are then taken from the float coordinates as rationals."""
    import math
    import numpy as np
    V = 2 * k + 3
    C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))]
                  for i in range(V)])
    M = C[0] / np.linalg.norm(C[0])
    # orthonormal basis of M-perp by Gram-Schmidt on e1..e4
    B = []
    for e in np.eye(4):
        v = e - (e @ M) * M
        for b in B: v = v - (v @ b) * b
        if np.linalg.norm(v) > 1e-9: B.append(v / np.linalg.norm(v))
        if len(B) == 3: break
    B = np.array(B)
    P = C[1:] @ B.T
    return [tuple(Fr(float(z)) for z in r) for r in P]

def random_G(N, rng):
    return [tuple(Fr(int(rng.gauss(0, 1) * 2 ** 20), 2 ** 20) for _ in range(3)) for _ in range(N)]
