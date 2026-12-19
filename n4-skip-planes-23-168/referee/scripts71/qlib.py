"""Batch 71: exact Lemma Q machinery (integers only).
H: list of int 4-vectors (vertices v_j), edges h_j=[v_j,v_{j+1}]. sph[j]: normal n_j of great sphere S_j (n_j.v_j = n_j.v_{j+1} = 0).
n0: normal of S_0. K: list of edges (pairs)."""
from core import *
E4 = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def gcross(a, b, c):
    return tuple(det4(a, b, c, e) for e in E4)       # n.x = det(a,b,c,x)
def dot(a, b): return sum(x*y for x, y in zip(a, b))
def addv(a, b): return tuple(x+y for x, y in zip(a, b))
def scal(k, a): return tuple(k*x for x in a)
def prim(v):
    from math import gcd
    g = 0
    for x in v: g = gcd(g, abs(x))
    return tuple(x//g for x in v) if g > 1 else v
def sph_through(v, w, u): return prim(gcross(v, w, u))
def crosscount(n, K):
    c = 0
    for (a, b) in K:
        s1, s2 = sg(dot(n, a)), sg(dot(n, b))
        if s1 == 0 or s2 == 0: raise Degenerate
        if s1 != s2: c += 1
    return c
def coeff2(z, v, y):
    """z in span(v,y): return signs of (lam, mu), z = lam v + mu y (exact via 2x2 minors on a nonsingular coordinate pair)"""
    for i in range(4):
        for k in range(i+1, 4):
            d = v[i]*y[k] - v[k]*y[i]
            if d != 0:
                lam = z[i]*y[k] - z[k]*y[i]; mu = v[i]*z[k] - v[k]*z[i]
                # consistency check: z*d == lam*v + mu*y
                assert all(z[t]*d == lam*v[t] + mu*y[t] for t in range(4)), 'not in span'
                return sg(lam)*sg(d), sg(mu)*sg(d)
    raise Degenerate
def on_arc(z, a, b):
    """z (in span(a,b)) lies in open short arc cone(a,b)?"""
    l, m = coeff2(z, a, b)
    if l == 0 or m == 0: raise Degenerate
    return l > 0 and m > 0
def ker4in3(a, b, c, d, n):
    """4 vectors in the 3-space n.x=0: kernel coefficients r with r_a a + ... = 0 (via 3x3 minors on coords dropping one with n_k != 0)"""
    k = next(i for i in range(4) if n[i] != 0)
    pr = lambda v: tuple(v[i] for i in range(4) if i != k)
    vs = [pr(a), pr(b), pr(c), pr(d)]
    r = [(-1)**t * det3(*[vs[s] for s in range(4) if s != t]) for t in range(4)]
    return r
def arcs_meet(a, b, c, d, n):
    """open short arcs cone(a,b), cone(c,d) in sphere n.x=0 intersect?"""
    r = ker4in3(a, b, c, d, n)
    if all(x == 0 for x in r): raise Degenerate
    s = [sg(x) for x in r]
    if 0 in s: raise Degenerate
    return s[0] == s[1] == -s[2] == -s[3]
def build_Q(H, sph, n0):
    """returns dict with arcs gamma_j (v_j, y'_j), g_j pieces, simplicity flags, fan triangles for Q_j and Y_0."""
    n = len(H); out = {'simple': True, 'fail': []}
    yp = []; gam_ok = True
    for j in range(n):
        nm, nj, np_ = sph[j-1], sph[j], sph[(j+1) % n]
        y = prim(gcross(nm, nj, n0)); z = prim(gcross(nm, nj, np_)); v = H[j]
        # C_j = span(v, y) must contain z
        cands = []
        for yy in (y, neg(y)):
            hit = on_arc(z, v, yy) or on_arc(neg(z), v, yy)
            cands.append((hit, yy))
        nh = sum(h for h, _ in cands)
        if nh != 1: out['fail'].append(('exactly-one-direction', j, nh)); out['simple'] = False
        yp.append(next(yy for h, yy in cands if not h) if nh < 2 else cands[0][1])
    out['yp'] = yp
    tris_Q = []; Ypieces = []
    for j in range(n):
        v, w = H[j], H[(j+1) % n]; a, b = yp[j], yp[(j+1) % n]; nj = sph[j]
        # w point of h_j on S_0
        d0, d1 = dot(n0, v), dot(n0, w)
        hit = None
        if sg(d0) * sg(d1) < 0: hit = addv(scal(abs(d1), v), scal(abs(d0), w))
        if hit is not None and on_arc(hit, a, b):
            m = neg(addv(a, b)); pieces = [(a, m), (m, b)]
        else:
            pieces = [(a, b)]
        Ypieces += pieces
        # simplicity: h_j vs g_j pieces ; gamma_j vs gamma_{j+1}
        for (c, d) in pieces:
            if arcs_meet(v, w, c, d, nj): out['simple'] = False; out['fail'].append(('h-g', j))
        if arcs_meet(v, a, w, b, nj): out['simple'] = False; out['fail'].append(('gam-gam', j))
        # fan from v over: [w, b] then reversed g pieces from b back to a
        tris_Q.append([(v, w, b)] + [(v, d, c) for (c, d) in reversed(pieces)])
    out['tris_Q'] = tris_Q; out['Ypieces'] = Ypieces
    return out
def chain_int(K, tris):
    return sum(arc_meets_tri(q0, q1, a, b, c) for (q0, q1) in K for (a, b, c) in tris)
def lemmaQ_check(H, sph, n0, K, o=None, full=True):
    """returns lk, bound, cj list, c0, and (if full) the exact identity / per-j checks"""
    HE = poly_edges(H); n = len(H)
    lk = lk_fan(HE, K)
    cj = [crosscount(sph[j], K) for j in range(n)]; c0 = crosscount(n0, K)
    R = {'lk': lk, 'cj': cj, 'c0': c0, 'bound': F2(sum(cj), 2) + F2(n*c0, 2)}
    if full:
        B = build_Q(H, sph, n0); R['simple'] = B['simple']; R['fail'] = B['fail']
        qj = [chain_int(K, T) for T in B['tris_Q']]
        if o is None:
            o = B['Ypieces'][0][0]
            o = tuple(x for x in prim(gcross(n0, (1, 2, 3, 5), (7, -1, 2, 3))))  # a point on S_0 (generic)
        Ytris = [(o, c, d) for (c, d) in B['Ypieces']]
        y0 = chain_int(K, Ytris)
        R['qj'] = qj; R['y0'] = y0; R['identity'] = (sum(qj) + y0 == lk)
        R['perj_ok'] = all(2*abs(q) <= c for q, c in zip(qj, cj))
        R['y0_ok'] = 2*abs(y0) <= n*c0
    return R
from fractions import Fraction
def F2(a, b): return Fraction(a, b)
