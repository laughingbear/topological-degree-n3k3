# B384 cold reader: own exact tools (fractions + z3 rational arithmetic; every z3 model is re-checked with fractions)
from fractions import Fraction as F
from z3 import Real, Solver, Or, And, Sum, sat, unsat, RealVal, Not
import itertools

def fr(v):
    return F(v.numerator_as_long(), v.denominator_as_long())

def mval(m, x):
    return fr(m.eval(x, model_completion=True))

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def nondeg(t):
    return any(c != 0 for c in cross(sub(t[1], t[0]), sub(t[2], t[0])))

def bary_exact(z, t):
    """None if z not in the plane of t, else (s0,s1,s2) barycentric coordinates (fractions)."""
    u, v, w = sub(t[1], t[0]), sub(t[2], t[0]), sub(z, t[0])
    n = cross(u, v)
    if dot(n, w) != 0: return None
    uu, uv, vv, wu, wv = dot(u, u), dot(u, v), dot(v, v), dot(w, u), dot(w, v)
    det = uu*vv - uv*uv
    s = F(wu*vv - wv*uv, 1) / det
    r = F(wv*uu - wu*uv, 1) / det
    return (1 - s - r, s, r)

def in_tri(z, t):
    b = bary_exact(z, t)
    return b is not None and all(c >= 0 for c in b)

def z3_not_in_tri(z, t):
    """z3 formula: the point z (z3 reals) is not in the closed triangle t (exact numbers)."""
    u, v = sub(t[1], t[0]), sub(t[2], t[0])
    n = cross(u, v)
    w = [z[k] - t[0][k] for k in range(3)]
    uu, uv, vv = dot(u, u), dot(u, v), dot(v, v)
    det = uu*vv - uv*uv
    wu = sum(w[k]*u[k] for k in range(3)); wv = sum(w[k]*v[k] for k in range(3))
    s = (wu*vv - wv*uv); r = (wv*uu - wu*uv)   # times det > 0
    off = sum(n[k]*w[k] for k in range(3))
    return Or(off > 0, off < 0, s < 0, r < 0, s + r > det)

def z3_in_tri(z, t, tag):
    a = [Real(f'in_{tag}_{k}') for k in range(3)]
    return And([x >= 0 for x in a] + [Sum(a) == 1] + [Sum([a[k]*t[k][c] for k in range(3)]) == z[c] for c in range(3)])

def proper_pair(t, tp):
    """True iff the closed triangles meet in nothing, or exactly in one point that is a corner of both. Exact (z3 LP)."""
    shared = [x for x in t if x in tp]
    if len(shared) > 1: return False
    s = Solver()
    a = [Real(f'a{k}') for k in range(3)]; b = [Real(f'b{k}') for k in range(3)]
    s.add([x >= 0 for x in a + b]); s.add(Sum(a) == 1, Sum(b) == 1)
    for c in range(3):
        s.add(Sum([a[k]*t[k][c] for k in range(3)]) == Sum([b[k]*tp[k][c] for k in range(3)]))
    if shared:
        s.add(a[t.index(shared[0])] < 1)   # a common point other than the shared corner
    return s.check() == unsat

def proper(tris):
    return all(nondeg(t) for t in tris) and all(proper_pair(a, b) for a, b in itertools.combinations(tris, 2))

def corners_of(tris):
    V = []
    for t in tris:
        for x in t:
            if x not in V: V.append(x)
    return V

def heights(tris, consecutive_only=None):
    """Directly from the definition: heights h on all corners, affine y_j with y_j = h on corners of t_j, y_j < h at all other corners.
    Returns (True, certificate) with the certificate re-checked in fractions, or (False, None).
    consecutive_only: list of unordered pairs (i,j); if given, only these pairs of triangles must be compatible
    (y_i < y_j at corners of t_j not in t_i and conversely, equal at shared corners) -- used for the no-cycle certificates."""
    k = len(tris)
    s = Solver()
    Y = [[Real(f'y{j}_{c}') for c in range(4)] for j in range(k)]
    def ev(y, x): return y[0] + y[1]*x[0] + y[2]*x[1] + y[3]*x[2]
    if consecutive_only is None:
        V = corners_of(tris)
        H = {x: Real(f'h{n}') for n, x in enumerate(V)}
        for j in range(k):
            for x in V:
                if x in tris[j]: s.add(ev(Y[j], x) == H[x])
                else: s.add(ev(Y[j], x) < H[x])
    else:
        for (i, j) in consecutive_only:
            for a, b in ((i, j), (j, i)):
                for x in tris[b]:
                    if x in tris[a]: s.add(ev(Y[a], x) == ev(Y[b], x))
                    else: s.add(ev(Y[a], x) < ev(Y[b], x))
    if s.check() != sat: return False, None
    m = s.model()
    Yv = [[mval(m, v) for v in y] for y in Y]
    def evf(y, x): return y[0] + y[1]*x[0] + y[2]*x[1] + y[3]*x[2]
    if consecutive_only is None:
        V = corners_of(tris)
        Hv = {x: mval(m, H[x]) for x in V}
        for j in range(k):
            for x in V:
                if x in tris[j]: assert evf(Yv[j], x) == Hv[x]
                else: assert evf(Yv[j], x) < Hv[x]
        return True, (Hv, Yv)
    else:
        for (i, j) in consecutive_only:
            for a, b in ((i, j), (j, i)):
                for x in tris[b]:
                    if x in tris[a]: assert evf(Yv[a], x) == evf(Yv[b], x)
                    else: assert evf(Yv[a], x) < evf(Yv[b], x)
        return True, Yv

def cycle(tris, order, mode, off=True, on_tri_not=None):
    """Is there a viewpoint that sees t_order[0] in front of t_order[1] in front of ... in front of t_order[0]?
    mode 'fin': a point z of 3-space; mode 'inf': a direction v.
    off=True: z must be on none of the triangles (strictly nearer then means b > 0).
    on_tri_not = c: instead z must lie ON some triangle and differ from the point c (c may be None); closed definition (p = z allowed).
    Returns (True, certificate) re-checked with fractions as a picture of one viewpoint and len(order) rays, or (False, None)."""
    n = len(order)
    s = Solver()
    z = [Real(f'z{c}') for c in range(3)]
    al, be = [], []
    for e in range(n):
        f, g = tris[order[e]], tris[order[(e+1) % n]]
        a = [Real(f'al{e}_{k}') for k in range(3)]; b = [Real(f'be{e}_{k}') for k in range(3)]
        al.append(a); be.append(b)
        s.add([x >= 0 for x in a + b])
        for c in range(3):
            s.add(Sum([a[k]*f[k][c] for k in range(3)]) - Sum([b[k]*g[k][c] for k in range(3)]) == z[c])
        if mode == 'fin':
            s.add(Sum(a) - Sum(b) == 1)
            if off: s.add(Sum(b) > 0)
        else:
            s.add(Sum(a) == Sum(b), Sum(a) > 0)
    if mode == 'fin':
        if on_tri_not is None and off:
            for t in tris: s.add(z3_not_in_tri(z, t))
        elif not off:
            s.add(Or([z3_in_tri(z, t, n_) for n_, t in enumerate(tris)]))
            if on_tri_not is not None:
                s.add(Or([z[c] != on_tri_not[c] for c in range(3)]))
    else:
        s.add(Or([z[c] != 0 for c in range(3)]))
    if s.check() != sat: return False, None
    m = s.model()
    zv = tuple(mval(m, x) for x in z)
    rays = []
    for e in range(n):
        f, g = tris[order[e]], tris[order[(e+1) % n]]
        av = [mval(m, x) for x in al[e]]; bv = [mval(m, x) for x in be[e]]
        sa, sb = sum(av), sum(bv)
        assert all(x >= 0 for x in av + bv)
        if not off and sb == 0:
            assert sa == 1
            p = tuple(sum(av[k]*f[k][c] for k in range(3)) for c in range(3))
            assert p == zv and in_tri(zv, f)
            rays.append((p, None)); continue
        assert sa > 0 and sb > 0
        p = tuple(sum(av[k]*f[k][c] for k in range(3)) / sa for c in range(3))
        q = tuple(sum(bv[k]*g[k][c] for k in range(3)) / sb for c in range(3))
        assert in_tri(p, f) and in_tri(q, g)     # independent membership test
        if mode == 'fin':
            # p = z + lam (q - z) with 0 < lam < 1  (off) ; 0 <= lam < 1 and q != z (closed definition)
            if q == zv:
                assert not off and p == zv
                rays.append((p, q)); continue
            c0 = [c for c in range(3) if q[c] != zv[c]][0]
            lam = (p[c0] - zv[c0]) / (q[c0] - zv[c0])
            assert all(p[c] == zv[c] + lam*(q[c] - zv[c]) for c in range(3))
            assert (0 < lam < 1) if off else (0 <= lam < 1)
        else:
            assert any(x != 0 for x in zv)
            sc = 1 / sa
            assert sc > 0 and all(p[c] == q[c] + sc*zv[c] for c in range(3))
        rays.append((p, q))
    if mode == 'fin' and off:
        assert not any(in_tri(zv, t) for t in tris)
    return True, (mode, zv, rays)

def any_cycle3(tris):
    for order in ((0, 1, 2), (0, 2, 1)):
        for mode in ('fin', 'inf'):
            ok, cert = cycle(tris, order, mode)
            if ok: return True, (order, cert)
    return False, None
