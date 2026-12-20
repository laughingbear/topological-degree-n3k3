"""Batch 77 cold review: independent exact test of the G_k identity and the per-tip reduction bound.
Convention used here: H' = tiny integer perturbation of H (a pushoff); all lk are lk(H', .) via lk_fan
(cone over H' from a fixed apex, intersected with the arcs of the second cycle). Q_k, P_k, W are exact
(unperturbed) integer polygons, so edges of W genuinely lie in S_k."""
import sys, random, json, math
sys.path[:0] = ['/home/claude/w15', '/home/claude/w15/lib', '/home/claude/arch/review73/work']
from core import det4, sg, neg, poly_edges, lk_fan, Degenerate
import f14

def gcross(a, b, c):
    return tuple(det4(a, b, c, e) for e in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)))

def rv(rng, R=10**6): return tuple(rng.randint(-R, R) for _ in range(4))

def arcs_cross_signed(a, b, c, d, N):
    """short arcs [a,b], [c,d] on the 2-sphere N^perp. Return 0 if disjoint, else sign of crossing of the
    directed path a->b over the directed edge c->d (= side of b w.r.t. great circle (c,d))."""
    s1 = sg(det4(a, b, c, N)); s2 = sg(det4(a, b, d, N))
    s3 = sg(det4(c, d, a, N)); s4 = sg(det4(c, d, b, N))
    if 0 in (s1, s2, s3, s4): raise Degenerate
    if s1 == s2 or s3 == s4: return 0
    # great circles meet at +-x; x = component; same point on both short arcs iff:
    # x = s*(a x b) x (c x d); the intersection lies on arc ab iff ... use: s3 == -s1 ?
    if s1 != s4: return 0
    return s4

def lin_coeffs(x, a, b, c, N):
    """x = al a + be b + ga c (x in span(a,b,c)=N^perp); return signs of (al,be,ga)."""
    D = det4(a, b, c, N)
    al = det4(x, b, c, N); be = det4(a, x, c, N); ga = det4(a, b, x, N)
    s = sg(D)
    return sg(al)*s, sg(be)*s, sg(ga)*s

def winding(Qpoly, pt, ref, N):
    tot = 0
    m = len(Qpoly)
    for i in range(m):
        tot += arcs_cross_signed(ref, pt, Qpoly[i], Qpoly[(i+1) % m], N)
    return tot

def tip_data(H, k, q, r):
    """sigma, phi, and list of crossings (point c, iota, in_negDelta) for non-adjacent edges."""
    n = len(H); vk, vk1 = H[k], H[(k+1) % n]
    P, R, om = f14.phi_parts(H, k, q, r)
    cr = f14.crossings(H, k, q, r)
    sigma = sum(c[1] for c in cr if c[2] < 0 and c[3] < 0 and c[4] < 0)
    pts = []
    for (l, e, sa, sb, st, _) in cr:
        vl, vl1 = H[l], H[(l+1) % n]
        d0, d1 = det4(vk, q, vk1, vl), det4(vk, q, vk1, vl1)
        c = tuple(abs(d1)*x + abs(d0)*y for x, y in zip(vl, vl1))
        iota = sg(d1)
        pts.append((c, iota, sa < 0 and sb < 0 and st < 0, e, st))
    return sigma, P + R, pts

def setup(H, qs, rng):
    n = len(H)
    Hp = [tuple(10**9*x + rng.randint(-1000, 1000) for x in p) for p in H]
    HE = poly_edges(Hp)
    x = lk_fan(HE, poly_edges([neg(p) for p in H]))
    N = [gcross(H[k], H[(k+1) % n], qs[k]) for k in range(n)]
    return Hp, HE, x, N

def rand_G(N, k, rng):
    n = len(N)
    return gcross(N[(k-1) % n], N[k], rv(rng))

def tip_test(H, qs, k, pk, pk1, HE, N, tdat, rng, nsamp=60):
    n = len(H); vk, vk1, q = H[k], H[(k+1) % n], qs[k]
    a, b, t = neg(vk), neg(vk1), neg(q)
    Q = [a, b, pk1, pk]
    lkQ = lk_fan(HE, poly_edges(Q))
    lkTri = lk_fan(HE, poly_edges([a, b, t]))
    lkP = lk_fan(HE, poly_edges([a, t, b, pk1, pk]))
    sigma, phi, pts = tdat
    Nk = N[k]
    for _ in range(20):
        ref = gcross(Nk, rv(rng), rv(rng))
        try:
            # orientation calibration: winding of boundary(-Delta) inside minus outside must be +1
            inside = tuple(x+y+z for x, y, z in zip(a, b, t))
            cal = winding([a, b, t], inside, ref, Nk) - winding([a, b, t], neg(inside), ref, Nk)
            if cal not in (1, -1): raise Degenerate
            wf = lambda p: cal * winding(Q, p, ref, Nk)
            wv = [wf(c) for (c, io, inn, e, st) in pts]
            def near(v):
                u = gcross(Nk, rv(rng), rv(rng)); su = max(abs(c) for c in u); sv = max(abs(c) for c in v)
                return tuple(10**9*su*x + sv*y for x, y in zip(v, u))
            wk0 = wf(near(vk)); wk1 = wf(near(vk1))
            # region samples
            sin, sout = [], []
            for _ in range(nsamp):
                al, be, ga = rng.randint(1, 10**6), rng.randint(1, 10**6), rng.randint(1, 10**6)
                sin.append(wf(tuple(al*x + be*y + ga*z for x, y, z in zip(a, b, t))))
                y = gcross(Nk, rv(rng), rv(rng))
                ca = lin_coeffs(y, a, b, t, Nk)
                (sin if ca == (1, 1, 1) else sout).append(wf(y))
            break
        except Degenerate:
            continue
    else:
        return None
    # identity pieces
    pent_ok = (lkQ == lkTri + lkP)
    tri_ok = (lkTri == sigma)
    # mechanism: lkQ = sum iota*(w - w(v_k)) + E, |E| <= 1
    Ssum = sum(io * (w - wk0) for (c, io, inn, e, st), w in zip(pts, wv))
    E = lkQ - Ssum
    # point admissibility: exists a with w in {a,a+1} at crossing pts in -Delta, {a-1,a} at others and at v_k, v_{k+1}
    win = [w for (c, io, inn, e, st), w in zip(pts, wv) if inn]
    wout = [w for (c, io, inn, e, st), w in zip(pts, wv) if not inn] + [wk0, wk1]
    def adm(win, wout):
        lo = min(wout + [w-1 for w in win]); hi = max(wout + [w-1 for w in win])
        for A in range(lo - 1, hi + 2):
            if all(w in (A, A+1) for w in win) and all(w in (A-1, A) for w in wout): return True
        return False
    padm = adm(win, wout)
    radm = adm(win + sin, wout + sout)
    allw = wv + [wk0, wk1] + sin + sout
    rng_w = max(allw) - min(allw)
    return dict(e=lkQ - phi, lkQ=lkQ, phi=phi, sigma=sigma, pent_ok=pent_ok, tri_ok=tri_ok, E=E,
                padm=padm, radm=radm, wrange=rng_w, ncross=len(pts))

def full_identity(H, qs, HE, x, N, rng, sig):
    n = len(H)
    p = [rand_G(N, k, rng) for k in range(n)]
    lW = lk_fan(HE, poly_edges(p))
    sQ = 0; sP = 0
    for k in range(n):
        a, b, t = neg(H[k]), neg(H[(k+1) % n]), neg(qs[k])
        sQ += lk_fan(HE, poly_edges([a, b, p[(k+1) % n], p[k]]))
        sP += lk_fan(HE, poly_edges([a, t, b, p[(k+1) % n], p[k]]))
    # how many W edges cross h_k inside S_k
    hits = 0
    for k in range(n):
        try: hits += arcs_cross_signed(p[k], p[(k+1) % n], H[k], H[(k+1) % n], N[k]) != 0
        except Degenerate: pass
    return (x == sig + sP + lW) and (x == sQ + lW), lW, hits
