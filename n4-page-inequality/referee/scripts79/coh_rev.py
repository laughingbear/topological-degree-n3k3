"""Reviewer's own coherent-page-system code (C5-C7): coherence, systems, x - sum P - tau, dual polygon W_g,
A = lk(H', W_g), sigma_k(-g_k), SL, B, hinge identity."""
import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from pages import page_points, min_pages, P_page


def normals(H, ws):
    n = len(H); return [cross(H[k], ws[k], H[(k+1) % n]) for k in range(n)]


def tsign(H, ws, k, y, r):
    n = len(H); _, _, t = coords(H[k], H[(k+1) % n], ws[k], y, r)
    if t == 0: raise Degen('t=0')
    return sg(t)


def coherent(H, ws, k, r, rng):
    """vertex k: some point p of G_k = S_{k-1} cap S_k (not +-v_k); same half-circle in S_k^+ and S_{k-1}^+ ?"""
    n = len(H)
    Nk = cross(H[k], ws[k], H[(k+1) % n]); Nm = cross(H[(k-1) % n], ws[(k-1) % n], H[k])
    p = cross(Nm, Nk, rvec(rng, 1000))
    a = tsign(H, ws, k, p, r); b = tsign(H, ws, (k-1) % n, p, r)
    return a == b


def systems(H, ws, r, rng):
    n = len(H); q = [ws[0]] + [None]*(n-1)
    for k in range(1, n):
        q[k] = ws[k]
        if not coherent(H, q, k, r, rng): q[k] = neg(ws[k])
    return [q, [neg(v) for v in q]]


def lk_edges(Aed, B, p):
    tot = 0
    for a0, a1 in Aed:
        nrm = cross(p, a0, a1)
        for j in range(len(B)):
            tot += seg_tri(B[j], B[(j+1) % len(B)], p, a0, a1, nrm)
    return tot


def tri_I(poly, T):
    a, b, c = T; nrm = cross(a, b, c); tot = 0; per = []
    for j in range(len(poly)):
        v = seg_tri(poly[j], poly[(j+1) % len(poly)], a, b, c, nrm); tot += v; per.append(v)
    return tot, per


def measure(H, qs, x, rng, M=10**6):
    n = len(H); r = rvec(rng, 10**7)
    inc = sum(0 if coherent(H, qs, k, r, rng) else 1 for k in range(n))
    tc = [tip_counts(H, qs, k, r) for k in range(n)]
    SP = sum(t['P'] for t in tc); tau = tau_minus(H, qs)
    N = normals(H, qs)
    g = []
    for k in range(n):
        gk = cross(N[(k-1) % n], N[k], N[(k+1) % n])
        if tsign(H, qs, k, gk, r) < 0: gk = neg(gk)
        g.append(gk)
    # sigma_k(-g_k): sum eps over H's crossings in Theta_k = (-v_k,-v_{k+1},g_k)
    sig = []
    for k in range(n):
        qq = list(qs); qq[k] = neg(g[k])
        sig.append(tip_counts(H, qq, k, r)['sigma'])
    Hp = pushoff(H, M); Hs = [scal(M, v) for v in H]
    p = rvec(rng, 10**12)
    A = lk_cone(g, Hp, p)
    A_ident = x - sum(sig)
    SL = lk_cone(Hs, Hp, p)
    Bn = Bown = Badj = 0
    for k in range(n):
        tot, per = tri_I(Hp, (H[k], H[(k+1) % n], g[k]))
        for l, v in enumerate(per):
            if l == k: Bown += v
            elif l in ((k-1) % n, (k+1) % n): Badj += v
            else: Bn += v
    B = Bn + Bown + Badj
    It = sum(tri_I(Hp, (g[(k-1) % n], g[k], g[(k+1) % n]))[0] for k in range(n))
    Wskip = [(g[(k-1) % n], g[(k+1) % n]) for k in range(n)]
    lsk = lk_edges(Wskip, Hp, p)
    return dict(inc=inc, x=x, SP=SP, tau=tau, gap=x - SP - tau, A=A, A_ident=A_ident, s=SP - sum(sig), SL=SL, B=B,
                B_nonadj=Bn, B_own=Bown, B_adj=Badj, SLmB=SL - B, sumIt=It, lkWskip=lsk, hinge_ok=(2*A == It + lsk),
                A_minus_tau=A - tau)


def rand_pages(H, rng):
    out = []
    for k in range(len(H)):
        pts = page_points(H, k, rng); out.append(rng.choice(pts) if rng.random() < 0.5 else neg(rng.choice(pts)))
    return out
