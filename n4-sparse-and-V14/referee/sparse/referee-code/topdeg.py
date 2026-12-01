# Referee's independent implementation of CLAIMS.md section 0 (exact integer arithmetic, no code from the bundle).
import itertools, random

def det4(a, b, c, d):
    s0 = a[0]*b[1]-a[1]*b[0]; s1 = a[0]*b[2]-a[2]*b[0]; s2 = a[0]*b[3]-a[3]*b[0]
    s3 = a[1]*b[2]-a[2]*b[1]; s4 = a[1]*b[3]-a[3]*b[1]; s5 = a[2]*b[3]-a[3]*b[2]
    c5 = c[2]*d[3]-c[3]*d[2]; c4 = c[1]*d[3]-c[3]*d[1]; c3 = c[1]*d[2]-c[2]*d[1]
    c2 = c[0]*d[3]-c[3]*d[0]; c1 = c[0]*d[2]-c[2]*d[0]; c0 = c[0]*d[1]-c[1]*d[0]
    return s0*c5 - s1*c4 + s2*c3 + s3*c2 - s4*c1 + s5*c0

def sgn(x): return (x > 0) - (x < 0)
def par(x): return -1 if bin(x).count('1') & 1 else 1
def bits(S):
    m = 0
    for v in S: m |= 1 << v
    return m

def facets(V):
    """ordered tuples (i, i+1, j, j+1) (indices mod V, so the closing edge appears as (V-1, 0)), one per facet"""
    out = {}
    for i in range(V):
        for j in range(V):
            e1 = (i, (i+1) % V); e2 = (j, (j+1) % V)
            if set(e1) & set(e2): continue
            key = frozenset(e1 + e2)
            if key not in out: out[key] = e1 + e2
    return list(out.values())

class Degenerate(Exception): pass

class Map:
    """C: list of V integer 4-vectors.  u: integer test vector.  Stores per facet (mask, s_G, mask of P_G(u))."""
    def __init__(self, C, u, F=None):
        self.C = C; self.V = V = len(C); self.F = F or facets(V); self.prof = []
        for G in self.F:
            rows = [C[g] for g in G]; D = det4(*rows)
            if D == 0: raise Degenerate
            s = sgn(D); neg = 0
            for k in range(4):
                r = rows[:]; r[k] = u; n = det4(*r)
                if n == 0: raise Degenerate
                if sgn(n) * s < 0: neg |= 1 << G[k]
            self.prof.append((bits(G), s, neg))
    # everything for the map C^(N) (vectors of bitmask N negated) follows from the profile:
    #   s'_G = s_G (-1)^{|G&N|},  P'_G = P_G xor (G&N)
    def deg(self, N=0):
        t = 0
        for g, s, neg in self.prof:
            if neg == g & N: t += s * par(neg)
        return t
    def w(self, T, N=0):
        """link degree of the face with bitmask T in the map C^(N)"""
        t = 0
        for g, s, neg in self.prof:
            if g & T == T and (neg ^ (g & N)) & ~T == 0: t += s * par(g & N)
        return t
    def is_face(self, T): return any(g & T == T for g, _, _ in self.prof)

def flip(C, N): return [[-a for a in r] if N >> i & 1 else r for i, r in enumerate(C)]

def fan(C, y, side=1):
    """(W): list over slots j=y+2..y-3 (side=-1: mirrored, j=y-2 down to y+3) of (j, j', covers?, s_G, tau_j, tau_j')"""
    V = len(C); a, q = ((y-1) % V, (y+1) % V) if side == 1 else ((y+1) % V, (y-1) % V); out = []
    t = [-x for x in C[q]]
    for i in range(2, V-2):
        j, j1 = ((y+i) % V, (y+i+1) % V)
        # facet order: side 1: (y-1, y, j, j+1); side -1: (y, y+1, j, j+1) = (y, a, j, j1)
        D = det4(C[a], C[y], C[j], C[j1]) if side == 1 else det4(C[y], C[a], C[j], C[j1])
        B = det4(C[a], C[j], C[j1], C[y])                      # basis (apex, j, j+1, y) as written in (W)
        ca = det4(t, C[j], C[j1], C[y]); cj = det4(C[a], t, C[j1], C[y]); cj1 = det4(C[a], C[j], t, C[y])
        if 0 in (D, B, ca, cj, cj1): raise Degenerate
        cov = ca*B > 0 and cj*B > 0 and cj1*B > 0
        tj = sgn(det4(C[a], C[y], C[j], C[q])) if side == 1 else None
        tj1 = sgn(det4(C[a], C[y], C[j1], C[q])) if side == 1 else None
        out.append((j, j1, cov, sgn(D), tj, tj1))
    return out
def fan_w(C, y, side=1): return sum(s for _, _, cov, s, _, _ in fan(C, y, side) if cov)

def sparse_cyclic(V):
    """all nonempty cyclically sparse subsets of Z_V as bitmasks"""
    full = (1 << V) - 1; out = []
    for m in range(1, 1 << V):
        rot = ((m << 1) | (m >> (V-1))) & full
        if m & rot == 0: out.append(m)
    return out
def path_subsets(V, y):
    """all nonempty subsets X of the path y+2..y-2 as (mask, |X|, blocks, sparse?)"""
    P = [(y+i) % V for i in range(2, V-1)]; out = []
    for m in range(1, 1 << len(P)):
        X = 0; k = 0; blocks = 0; prev = False
        for i, v in enumerate(P):
            on = m >> i & 1
            if on: X |= 1 << v; k += 1; blocks += not prev
            prev = bool(on)
        out.append((X, k, blocks, blocks == k))
    return out

# ---------------- map generators
def rand_map(V, rng, R=30): return [[rng.randint(-R, R) for _ in range(4)] for _ in range(V)]
def twisted_moment(V, rng):
    ts = sorted(rng.sample(range(-20, 21), V)); mode = rng.randrange(4)
    sg = [rng.choice((1, -1)) if mode == 0 else (-1) ** i if mode == 1 else (-1) ** i * rng.choice((1, 1, 1, -1)) if mode == 2
          else (-1) ** (i * (i + 1) // 2) for i in range(V)]
    C = [[sg[i] * t ** k for k in range(4)] for i, t in enumerate(ts)]
    for r in C: r[rng.randrange(4)] += rng.randint(-2, 2)
    return C
def trig_map(V, rng):
    """integer points near two-frequency circles (cyclic-polytope-like and star-like), randomly sign-twisted"""
    import math
    p, q = rng.choice(((1, 2), (1, 3), (2, 3), (1, 4), (2, 5), (3, 4)))
    C = []
    for i in range(V):
        th = 2 * math.pi * i / V + rng.uniform(-.05, .05)
        v = [round(1000 * f) + rng.randint(-3, 3) for f in (math.cos(p*th), math.sin(p*th), math.cos(q*th), math.sin(q*th))]
        C.append(v)
    if rng.random() < .5: C = flip(C, rng.getrandbits(V))
    return C
def gen(V, rng):
    r = rng.random()
    return rand_map(V, rng) if r < .4 else twisted_moment(V, rng) if r < .75 else trig_map(V, rng)
def rand_u(rng): return [rng.randint(-997, 997) for _ in range(4)]
