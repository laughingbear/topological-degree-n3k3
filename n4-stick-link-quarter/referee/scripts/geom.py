"""Batch 65 referee: exact linking numbers and wedge/lune counts, written from the definitions.
All arithmetic on Python ints (exact).  Polygons are lists of integer tuples.
R^3: points in Z^3.  S^3: points in Z^4 \\ 0, representing the rays x/|x|; edges are short great arcs.
"""
import random

class Degenerate(Exception):
    pass

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def smul(k, a): return tuple(k * x for x in a)
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def det3(a, b, c): return dot(a, cross(b, c))
def det4(a, b, c, d):
    m = [a, b, c, d]
    # Laplace on first row (rows are vectors)
    s = 0
    for k in range(4):
        minor = [[m[r][c2] for c2 in range(4) if c2 != k] for r in range(1, 4)]
        s += (-1) ** k * m[0][k] * det3(*minor)
    return s
def sgn(x):
    if x == 0: raise Degenerate()
    return 1 if x > 0 else -1

# ---------------- R^3 ----------------
def seg_tri(q, r, p, a, b):
    """signed intersection of oriented segment q->r with oriented triangle (p,a,b); 0 if none."""
    dq = det3(sub(a, p), sub(b, p), sub(q, p))
    dr = det3(sub(a, p), sub(b, p), sub(r, p))
    if dq == 0 or dr == 0: raise Degenerate()
    if (dq > 0) == (dr > 0): return 0
    d = sub(r, q)
    s1 = det3(d, sub(p, q), sub(a, q)); s2 = det3(d, sub(a, q), sub(b, q)); s3 = det3(d, sub(b, q), sub(p, q))
    if s1 == 0 or s2 == 0 or s3 == 0: raise Degenerate()
    if (s1 > 0) == (s2 > 0) == (s3 > 0):
        return 1 if dr > 0 else -1
    return 0

def line_tri(q, r, p, a, b):
    """signed intersection of the full line through q, r oriented q->r with triangle (p,a,b)."""
    n = cross(sub(a, p), sub(b, p))
    dd = dot(n, sub(r, q))
    if dd == 0: raise Degenerate()
    d = sub(r, q)
    s1 = det3(d, sub(p, q), sub(a, q)); s2 = det3(d, sub(a, q), sub(b, q)); s3 = det3(d, sub(b, q), sub(p, q))
    if s1 == 0 or s2 == 0 or s3 == 0: raise Degenerate()
    if (s1 > 0) == (s2 > 0) == (s3 > 0):
        return 1 if dd > 0 else -1
    return 0

def lk_R3(A, B, p=None):
    """lk = I(cone_p(A), B).  Sign normalised so the standard Hopf link gives +1 (see selftest)."""
    if p is None: p = (7919, -104729, 15485863 % 99991)
    L, n = len(A), len(B)
    tot = 0
    for i in range(L):
        for j in range(n):
            tot += seg_tri(B[j], B[(j+1) % n], p, A[i], A[(i+1) % L])
    return tot

def winding_line(A, q, r, p=None):
    """I(cone_p(A), line q->r)  (linking of A with the oriented line)."""
    if p is None: p = (7919, -104729, 15485863 % 99991)
    L = len(A)
    return sum(line_tri(q, r, p, A[i], A[(i+1) % L]) for i in range(L))

def wedge_counts_R3(A, B):
    """c[i][j] = Fable-independent own definition: edge i of A crosses plane P_j inside W_j = {s t > 0},
    sign = sign det(v_j, u_j, a_{i+1}-a_i).  Returns matrix and crossing-count matrix."""
    L, n = len(A), len(B)
    C = [[0]*n for _ in range(L)]; K = [[0]*n for _ in range(L)]
    for j in range(n):
        b = B[j]; u = sub(B[j-1], b); v = sub(B[(j+1) % n], b)
        w = cross(u, v)
        for i in range(L):
            a0, a1 = A[i], A[(i+1) % L]
            h0 = dot(w, sub(a0, b)); h1 = dot(w, sub(a1, b))
            if h0 == 0 or h1 == 0: raise Degenerate()
            if (h0 > 0) == (h1 > 0): continue
            K[i][j] = 1
            # y = (h0-h1)(x-b), x = a0 + h0/(h0-h1) (a1-a0)
            y = add(smul(h0 - h1, sub(a0, b)), smul(h0, sub(a1, a0)))
            s_ = dot(cross(y, v), w); t_ = dot(cross(u, y), w)
            if s_ == 0 or t_ == 0: raise Degenerate()
            if (s_ > 0) == (t_ > 0):
                C[i][j] = sgn(det3(v, u, sub(a1, a0)))
    return C, K

# ---------------- S^3 ----------------
def kernel45(cols):
    """cols: 5 vectors in Z^4; returns integer kernel vector k with sum k_m cols_m = 0 (Cramer)."""
    k = []
    for m in range(5):
        rest = [cols[t] for t in range(5) if t != m]
        k.append((-1) ** m * det4(*rest))
    return k

def arc_tri_S3(b0, b1, p, a0, a1):
    """signed intersection of geodesic arc b0->b1 with spherical triangle (p,a0,a1)."""
    k = kernel45([b0, b1, tuple(-x for x in p), tuple(-x for x in a0), tuple(-x for x in a1)])
    if any(x == 0 for x in k): raise Degenerate()
    s0 = k[0] > 0
    if all((x > 0) == s0 for x in k):
        return sgn(det4(p, a0, a1, b1))
    return 0

def lk_S3(A, B, p=None):
    if p is None: p = (7919, -104729, 99991, 31337)
    L, n = len(A), len(B)
    return sum(arc_tri_S3(B[j], B[(j+1) % n], p, A[i], A[(i+1) % L]) for i in range(L) for j in range(n))

def neg(P): return [tuple(-x for x in v) for v in P]

def lune_counts_S3(A, B):
    """own: edge i of A crosses great sphere P_j=span(b_{j-1},b_j,b_{j+1}) at x = s b_{j-1} + al b_j + t b_{j+1};
    counted iff s t > 0, sign = sign D(a_{i+1})."""
    L, n = len(A), len(B)
    C = [[0]*n for _ in range(L)]; K = [[0]*n for _ in range(L)]
    for j in range(n):
        bm, b, bp = B[j-1], B[j], B[(j+1) % n]
        for i in range(L):
            a0, a1 = A[i], A[(i+1) % L]
            D0 = det4(bm, b, bp, a0); D1 = det4(bm, b, bp, a1)
            if D0 == 0 or D1 == 0: raise Degenerate()
            if (D0 > 0) == (D1 > 0): continue
            K[i][j] = 1
            sg = 1 if D0 > 0 else -1
            x = tuple(sg * (D0 * y1 - D1 * y0) for y0, y1 in zip(a0, a1))  # positive point on the arc
            s_ = det4(x, b, bp, a0) * sg; t_ = det4(bm, b, x, a0) * sg  # common factor 1/D0 has sign sg
            if s_ == 0 or t_ == 0: raise Degenerate()
            if (s_ > 0) == (t_ > 0):
                C[i][j] = 1 if D1 > 0 else -1
    return C, K

# ---------------- random generators ----------------
def rand_poly(m, dim, R, rng):
    return [tuple(rng.randint(-R, R) for _ in range(dim)) for _ in range(m)]

def lift(P):  # R^3 -> hemisphere x0>0 of S^3
    return [(1,) + tuple(v) for v in P]
