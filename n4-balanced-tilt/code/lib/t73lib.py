"""Batch 73: exact checks of Fable round 11 (Lemma S0, Theorems T and S). Integer vectors in Z^4."""
from core import *
from qlib import gcross, dot, addv, scal, prim, on_arc, coeff2, chain_int
L = 10**6
PUSH = 10**15
def side(n, v):
    s = sg(dot(n, v))
    if s == 0: raise Degenerate
    return s
def cross_pt(n, a, b):
    """point of short arc (a,b) on sphere n.x=0 (endpoint signs opposite)"""
    da, db = dot(n, a), dot(n, b)
    return prim(addv(scal(abs(db), a), scal(abs(da), b)))
def ncross(n, E):
    c = 0
    for (a, b) in E:
        if side(n, a) != side(n, b): c += 1
    return c
def ncross_side(n, E, nS, s):
    """crossings of edges E with sphere n, located in hemisphere sign s of nS"""
    c = 0
    for (a, b) in E:
        if side(n, a) != side(n, b):
            p = cross_pt(n, a, b)
            if side(nS, p) == s: c += 1
    return c
def split_K(K, nS):
    """K: list of vertices (closed polygon). Returns (Kp, Km, Lam, r, info): Kp, Km edge lists of K~_+, K~_- ; Lam vertex list.
    Crossing points ordered along K starting from an up-crossing x_1."""
    n = len(K); pts = []   # (index after which, point, direction +1 = into B_+)
    for i in range(n):
        a, b = K[i], K[(i+1) % n]
        sa, sb = side(nS, a), side(nS, b)
        if sa != sb: pts.append((i, cross_pt(nS, a, b), sb))
    if not pts: return None
    # rotate so first is up
    k0 = next(t for t, p in enumerate(pts) if p[2] == 1)
    pts = pts[k0:] + pts[:k0]
    r = len(pts) // 2
    import math
    nn = math.sqrt(sum(float(t)*t for t in nS))
    def push(p, sgn):
        pn = math.sqrt(sum(float(t)*t for t in p)); Lp = int(PUSH * nn / pn) + 1
        return addv(scal(Lp, p), scal(sgn, nS))
    up = lambda p: push(p, 1); dn = lambda p: push(p, -1)
    Kp = []; Km = []; Lam = []
    for t in range(len(pts)):
        i, p, d = pts[t]; i2, p2, d2 = pts[(t+1) % len(pts)]
        # K vertices strictly between crossing t and t+1 : indices i+1 .. i2 (mod n)
        vs = []; j = (i + 1) % n
        while True:
            vs.append(K[j])
            if j == i2: break
            j = (j + 1) % n
        if d == 1:   # up-arc x -> y in B_+ ; then g (pushed up) from y to next x
            path = [up(p)] + vs + [up(p2)]
            Kp += [(path[s], path[s+1]) for s in range(len(path)-1)]
        else:        # down-arc y -> x in B_-
            path = [dn(p)] + vs + [dn(p2)]
            Km += [(path[s], path[s+1]) for s in range(len(path)-1)]
        Lam.append(p)
    # closing pieces: K~_+ also needs g_i (pushed up) y_i -> x_{i+1}: i.e. from up(y) to up(x_next): for down-arcs we add pushed-up chord
    for t in range(len(pts)):
        i, p, d = pts[t]; i2, p2, d2 = pts[(t+1) % len(pts)]
        if d == -1: Kp.append((up(p), up(p2)))     # g: y_t -> x_{t+1} pushed into B_+
        else: Km.append((dn(p), dn(p2)))           # u: x_t -> y_t pushed into B_-
    return Kp, Km, Lam, r
def winding_rel(Lam, z, z0, nS):
    """omega_Lam(z) - omega_Lam(z0) on the 2-sphere n.x=0: signed crossings of short arc z0->z with polygon Lam.
    sign = sg det(nS, u, v, z) for crossing edge (u,v)? computed as side of z w.r.t. plane span(u,v,nS)."""
    w = 0; m = len(Lam)
    for t in range(m):
        u, v = Lam[t], Lam[(t+1) % m]
        nu = gcross(u, v, nS)          # normal of great sphere spanned by u,v,nS ; meets Sigma in circle through u,v
        s0, s1 = sg(dot(nu, z0)), sg(dot(nu, z))
        if s0 == 0 or s1 == 0: raise Degenerate
        if s0 == s1: continue
        # does short arc (z0,z) cross the short arc (u,v)?  crossing point c of (z0,z) with that great circle
        c = cross_pt(nu, z0, z)
        cu = gcross(nS, u, c)  # check c (or -c) in short arc (u,v): c in cone(u,v)
        try:
            inarc = on_arc(c, u, v)
        except AssertionError:
            raise Degenerate
        if inarc: w += s1
    return w
def E_sigma(H, Lam, nS, z0):
    """sum over z in H cap Sigma of s_z * (omega(z) - omega(z0)); s_z = +1 if H passes into B_+."""
    n = len(H); E = 0; m = 0
    for i in range(n):
        a, b = H[i], H[(i+1) % n]
        sa, sb = side(nS, a), side(nS, b)
        if sa != sb:
            z = cross_pt(nS, a, b); E += sb * winding_rel(Lam, z, z0, nS); m += 1
    return E, m // 2
# ---------- chains ----------
def far_point(nS, c, d, toward, Hs):
    """point where the arc from c along great circle through c,d (direction of d) first reaches Sigma: returns +-y"""
    raise NotImplementedError
def circle_sigma_pt(nA, nB, nS):
    return prim(gcross(nA, nB, nS))
def first_hit(v, y, avoid=None):
    """v off Sigma; y, -y = the two Sigma points of a great circle through v. Return the one whose short arc from v avoids `avoid`."""
    if avoid is None: raise Degenerate
    if on_arc(avoid, v, y): return neg(y)
    if on_arc(avoid, v, neg(y)): return y
    raise Degenerate
def fan(apex, poly):
    m = len(poly); T = []
    for t in range(m):
        u, v = poly[t], poly[(t+1) % m]
        if u == apex or v == apex: continue
        T.append((apex, u, v))
    return T
def short_arc_pts(c, d):
    if c == neg(d): raise Degenerate
    return []
def S_chains(H, sph, nS, s):
    """Theorem S chains Q_j^s (s=+1: B_+) as fan-triangle lists, one per edge. sph[j]: normal of S_j (contains edge j)."""
    n = len(H); R = {}
    for j in range(n):
        v = H[j]
        if side(nS, v) != s: continue
        nm, nj, np_ = sph[j-1], sph[j], sph[(j+1) % n]
        y = circle_sigma_pt(nm, nj, nS)           # G_j cap Sigma
        q = prim(gcross(nm, nj, np_))             # G_j cap G_{j+1}
        qs = q if side(nS, q) == s else neg(q)
        R[j] = first_hit(v, y, qs)                # rho_j end point on Sigma, away from q_j (in this hemisphere)
    chains = {}
    for j in range(n):
        v, w = H[j], H[(j+1) % n]; sv, sw = side(nS, v), side(nS, w)
        if sv != s and sw != s: continue
        if sv == s and sw == s:
            poly = [v, w, R[(j+1) % n], R[j]]; apex = v
        elif sv == s:
            c = cross_pt(nS, v, w); poly = [v, c, R[j]]; apex = v
        else:
            c = cross_pt(nS, v, w); poly = [c, w, R[(j+1) % n]]; apex = w
        chains[j] = fan(apex, poly)
    return chains
def T_chains(G, nS, s):
    """Theorem T sector chains W_j^s for vertices v_j in hemisphere s. Vertex sphere of v_j = span(v_{j-1},v_j,v_{j+1})."""
    n = len(G); chains = {}
    for j in range(n):
        v = G[j]
        if side(nS, v) != s: continue
        vm, vp = G[j-1], G[(j+1) % n]
        # A_j end: along circle(v, vp) in direction of vp to Sigma
        y = prim(addv(scal(dot(nS, vp), v), scal(-dot(nS, v), vp)))
        # point reached from v moving toward vp: if vp in same hemisphere, it's the y beyond vp; else crossing point
        if side(nS, vp) == s:
            a_inf = y if on_arc(vp, v, y) else neg(y)
        else:
            a_inf = cross_pt(nS, v, vp)
        if side(nS, vm) == s:
            # B_j: extend e_{j-1} beyond v: from v along circle(vm,v) away from vm
            yb = prim(addv(scal(dot(nS, v), vm), scal(-dot(nS, vm), v)))
            b_inf = yb if on_arc(v, vm, yb) else neg(yb)
            # b_inf: v lies on short arc (vm, b_inf)
            if not on_arc(v, vm, b_inf): raise AssertionError('b_inf')
            poly = [b_inf, v, a_inf]
        else:
            c = cross_pt(nS, vm, v); poly = [c, v, a_inf]
        chains[j] = fan(v, poly)
    return chains
