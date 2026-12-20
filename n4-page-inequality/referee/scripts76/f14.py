"""Batch 76: exact tests of Fable round 14 (P590 reply). Integer arithmetic except T5 quadrant coords (Fractions)."""
import sys, random, math, json
sys.path[:0] = ['/home/claude/review76/work', '/home/claude/w46', '/home/claude/arch/review73/work']
from fractions import Fraction as Fr
from core import det4, sg, neg, poly_edges, lk_fan, join_count, Degenerate, rand_vec
from t73a import pert
from qlib import crosscount

def xH(H, rng):
    K = poly_edges(pert([neg(p) for p in H], rng, M=10**9, r=10))
    Hs = [tuple(10**9 * c for c in p) for p in H]
    return lk_fan(poly_edges(Hs), K)

def eps(H, k, l):
    n = len(H); return sg(det4(H[k], H[(k+1) % n], H[l], H[(l+1) % n]))

def crossings(H, k, q, r):
    """non-adjacent h_l crossing S_k=span(h_k,q): list of (l, eps, sa, sb, st, (a,b,t) as det numerators/common den)"""
    n = len(H); vk, vk1 = H[k], H[(k+1) % n]
    den = det4(vk, vk1, q, r)
    if den == 0: raise Degenerate
    out = []
    for l in range(n):
        if l in (k, (k-1) % n, (k+1) % n): continue
        vl, vl1 = H[l], H[(l+1) % n]
        d0, d1 = det4(vk, q, vk1, vl), det4(vk, q, vk1, vl1)
        if d0 == 0 or d1 == 0: raise Degenerate
        if (d0 > 0) == (d1 > 0): continue
        c = tuple(abs(d1)*x + abs(d0)*y for x, y in zip(vl, vl1))
        a = det4(c, vk1, q, r); b = det4(vk, c, q, r); t = det4(vk, vk1, c, r)
        if 0 in (a, b, t): raise Degenerate
        s = sg(den)
        out.append((l, eps(H, k, l), sg(a)*s, sg(b)*s, sg(t)*s, (a*s, b*s, t*s)))
    return out

def phi_parts(H, k, q, r):
    P = R = om = 0
    for (l, e, sa, sb, st, _) in crossings(H, k, q, r):
        if st > 0:
            om += e
            if e == 1: P += 1
        else:
            neg_in = (sa < 0 and sb < 0)
            if e == 1 and neg_in: R += 1
            if e == -1 and not neg_in: R += 1
    return P, R, om

def quad_min(pts):
    """pts: list of (A,B,w); min over (X,Y) of sum w over A<X,B<Y (empty set allowed -> <=0). Returns (val, X, Y)."""
    best = (0, None, None)
    if not pts: return best
    As = sorted(set(p[0] for p in pts)); Bs = sorted(set(p[1] for p in pts))
    for X in As:
        sub = sorted([(p[1], p[2]) for p in pts if p[0] <= X])
        s = 0; i = 0
        while i < len(sub):
            Y = sub[i][0]
            while i < len(sub) and sub[i][0] == Y: s += sub[i][1]; i += 1
            if s < best[0]: best = (s, X, Y)
    return best

def complement_basis(vk, vk1, rng):
    """two integer vectors u1,u2 with span(vk,vk1,u1,u2)=R^4, u_i orthogonal to vk,vk1 (via generalized cross products)."""
    from t73a import gcross
    while True:
        e = rand_vec(rng, 50); u1 = gcross(vk, vk1, e)
        f = rand_vec(rng, 50); u2 = gcross(vk, vk1, u1) if False else gcross(vk, vk1, f)
        if det4(vk, vk1, u1, u2) != 0: return u1, u2

def min_phi(H, k, rng, nth=96, want_q=False):
    """sample the pencil; for each half-sphere S^+ (given by w) min over apex of phi_k = P + #{eps=-1 in S^-} + quadmin.
    Also return min over pencil of P_k (lemma (N))."""
    n = len(H); vk, vk1 = H[k], H[(k+1) % n]
    u1, u2 = complement_basis(vk, vk1, rng)
    s1 = max(abs(c) for c in u1); s2 = max(abs(c) for c in u2)
    best = None; bestP = None; r = rand_vec(rng, 10**6)
    th0 = rng.random() * 2 * math.pi
    for i in range(nth):
        th = th0 + 2 * math.pi * i / nth
        M = 10**8
        w = tuple(int(round(M*math.cos(th)/s1*x + M*math.sin(th)/s2*y)) for x, y in zip(u1, u2))
        try: cr = crossings(H, k, w, r)
        except Degenerate: continue
        P = sum(1 for c in cr if c[4] > 0 and c[1] == 1)
        Nm = sum(1 for c in cr if c[4] < 0 and c[1] == -1)
        pts = [(Fr(c[5][0], -c[5][2]), Fr(c[5][1], -c[5][2]), c[1]) for c in cr if c[4] < 0]
        qm, X, Y = quad_min(pts)
        val = P + Nm + qm
        if best is None or val < best[0]: best = (val, w, pts, X, Y)
        if bestP is None or P < bestP: bestP = P
    return best, bestP

def apex_from(H, k, w, pts, X, Y):
    """an integer apex q in S^+ with -Delta_k = lower-left quadrant just containing (A<=X,B<=Y)."""
    n = len(H); vk, vk1 = H[k], H[(k+1) % n]
    if X is None:
        Xs = min([p[0] for p in pts], default=Fr(0)) - 1; Ys = min([p[1] for p in pts], default=Fr(0)) - 1
    else:
        As = sorted(set(p[0] for p in pts)); Bs = sorted(set(p[1] for p in pts))
        ia = As.index(X); ib = Bs.index(Y)
        Xs = (As[ia] + As[ia+1]) / 2 if ia + 1 < len(As) else As[ia] + 1
        Ys = (Bs[ib] + Bs[ib+1]) / 2 if ib + 1 < len(Bs) else Bs[ib] + 1
    # q = -Xs vk - Ys vk1 + w   (t'=1, A'=-Xs, B'=-Ys)
    D = Xs.denominator * Ys.denominator
    return tuple(int(-Xs*D)*a + int(-Ys*D)*b + D*c for a, b, c in zip(vk, vk1, w))

def DH_direct(H, qs, rng):
    """D_H = lk(Gamma,K) - 1/2 sum beta, Gamma = (v0,q0,v1,q1,...) (this is Gamma_ev with tips j=2k+1)."""
    n = len(H); G = []
    for k in range(n): G += [H[k], qs[k]]
    sc = 10**0
    K = poly_edges(pert([neg(p) for p in H], rng, M=10**9, r=10))
    Gs = [tuple(10**9 * c for c in p) for p in G]
    lk = lk_fan(poly_edges(Gs), K)
    beta = 0
    for k in range(n):
        nrm = [det4(H[k], qs[k], H[(k+1) % n], e) for e in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))]
        beta += crosscount(nrm, K)
    return lk - beta / 2, lk, beta / 2
