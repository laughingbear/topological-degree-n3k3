"""Batch 74 referee: merged per-plane chains W_j = Q_j + Delta_j with FREE spoke directions (exact integers).
Chain half Hc (one parity of vertices of Gamma); its edges are f_j (tips j of the other parity); S_j = P_j; S_0 = n0.
K = small perturbation of -(K half). T_j = K.(Q_j + Delta_j).  Lemma-Q identity: sum_j T_j + K.Y0 = lk(Gamma, K)."""
import sys, random
sys.path.insert(0, '/home/claude/arch/review73/work')
from core import *
from qlib import gcross, dot, addv, scal, prim, on_arc, coeff2, chain_int, arcs_meet, ker4in3, crosscount
from t73lib import side, cross_pt, split_K, E_sigma, ncross
import math

def vplane(P, j): V = len(P); return prim(gcross(P[j-1], P[j], P[(j+1) % V]))
def D(P, *idx): V = len(P); return det4(*[P[i % V] for i in idx])
def AB(P):
    V = len(P); A = []; B = []
    for j in range(V):
        n = vplane(P, j); a = b = 0
        for i in range(V):
            if (i - (j-2)) % V in (0, 1, 2, 3): continue
            s1, s2 = sg(dot(n, P[i])), sg(dot(n, P[(i+1) % V]))
            if s1 == 0 or s2 == 0: raise Degenerate
            if s1 != s2: a += 1
            else: b += 1
        A.append(a); B.append(b)
    return A, B
def maxabs(v): return max(abs(t) for t in v)
def tilt(n, rng): return addv(scal(10**5, n), rand_vec(rng, maxabs(n)))
def pertK(Q, rng, M=10**9, r=10): return [tuple(M*x + rng.randint(-r, r) for x in p) for p in Q]

def in_cone3(x, a, b, c, n):
    r = ker4in3(a, b, c, x, n)
    if 0 in r: raise Degenerate
    s = [sg(t) for t in r]
    return s[0] == s[1] == s[2] == -s[3]
def wind(x, tris, n, N):
    w = 0
    for (a, b, c) in tris:
        o = sg(det4(a, b, c, N))
        if o == 0: continue
        if in_cone3(x, a, b, c, n): w += o
    return w
def scale_to(v, ref):
    k = max(1, int(math.sqrt(sum(float(t)**2 for t in ref)) / math.sqrt(sum(float(t)**2 for t in v))))
    return scal(k, v)
def arc_cross_point(a1, a2, b1, b2, n):
    r = ker4in3(a1, a2, b1, b2, n)
    return addv(scal(abs(r[0]), a1), scal(abs(r[1]), a2))

def plane_table(P, par, n0, rng):
    """Chain half = vertices of parity par (0: ev = p_0,p_2,..; 1: od). Tips j have parity 1-par.
    Returns per tip-plane data for all 4 spoke-sign combos x 2 g-choices, and the y-points."""
    V = len(P); H = [P[k] for k in range(par, V, 2)]; n = len(H)
    js = [(2*k + par + 1) % V for k in range(n)]          # edge H[k]H[k+1] = f_j, j = 2k+par+1
    sph = [vplane(P, j) for j in js]
    ys = [prim(gcross(sph[k-1], sph[k], n0)) for k in range(n)]   # spoke circle C_k (= G at joint H[k]) meets S_0
    return H, js, sph, ys

def chain_tris(v, w, a, b, gch):
    if gch == 0: pieces = [(a, b)]
    else: m = neg(addv(a, b)); pieces = [(a, m), (m, b)]
    tris = [(v, w, b)] + [(v, d, c) for (c, d) in reversed(pieces)]
    return tris, pieces

def curve_arcs(P, j, v, w, a, b, pieces):
    V = len(P); pm, p0, pp = P[j-1], P[j], P[(j+1) % V]
    assert pm == v and pp == w
    arcs = [(pm, p0), (p0, pp), (w, b)] + [(d, c) for (c, d) in reversed(pieces)] + [(a, v)]
    return arcs
def self_crossings(arcs, n):
    L = len(arcs); X = []
    for s in range(L):
        for t in range(s+2, L):
            if s == 0 and t == L-1: continue
            a1, a2 = arcs[s]; b1, b2 = arcs[t]
            r = ker4in3(a1, a2, b1, b2, n)
            if all(x == 0 for x in r): raise Degenerate
            sg_ = [sg(x) for x in r]
            if 0 in sg_: continue          # circles meet at an endpoint (structural: shared circle G_j / antipodal endpoint)
            if sg_[0] == sg_[1] == -sg_[2] == -sg_[3]: X.append((s, t))
    return X

def K_crossings(K, n):
    out = []
    for (u, v) in K:
        s1, s2 = sg(dot(n, u)), sg(dot(n, v))
        if s1 == 0 or s2 == 0: raise Degenerate
        if s1 != s2: out.append((cross_pt(n, u, v), s2))      # +1: enters positive side
    return out

def analyse_plane(P, j, v, w, a, b, gch, K, n, rng, nsamp=0):
    V = len(P)
    tris, pieces = chain_tris(v, w, a, b, gch)
    Dl = (P[j-1], P[j], P[(j+1) % V])
    T = chain_int(K, tris) + chain_int(K, [Dl])
    arcs = curve_arcs(P, j, v, w, a, b, pieces)
    X = self_crossings(arcs, n)
    R = {'T': T, 'nx': len(X), 'simple': len(X) == 0}
    if nsamp >= 0:
        N = n; alltris = tris + [Dl]
        kc = K_crossings(K, n); R['beta'] = len(kc)
        wv = [(wind(x, alltris, n, N), s) for (x, s) in kc]
        pred = sum(s*wk for wk, s in wv); R['pred'] = pred
        vals = [wk for wk, _ in wv]
        # quadrant points near each self-crossing
        qv = []
        for (s, t) in X:
            a1, a2 = arcs[s]; b1, b2 = arcs[t]
            Xp = arc_cross_point(a1, a2, b1, b2, n)
            A2 = scale_to(a2, Xp); B2 = scale_to(b2, Xp); Xs = scal(10**7, Xp)
            for e1 in (1, -1):
                for e2 in (1, -1):
                    qv.append(wind(addv(addv(Xs, scal(e1, A2)), scal(e2, B2)), alltris, n, N))
        sv = []
        for _ in range(nsamp):
            x = addv(addv(scal(rng.randint(-99, 99), Dl[0]), scal(rng.randint(-99, 99), Dl[1])), scal(rng.randint(-99, 99), Dl[2]))
            if any(x):
                try: sv.append(wind(x, alltris, n, N))
                except Degenerate: pass
        allv = vals + qv + sv
        R['range'] = max(allv) - min(allv) if allv else 0
        R['qrange'] = (max(qv) - min(qv)) if qv else None
        if len(X) == 1 and qv:
            hi, lo = max(qv), min(qv)
            Pp = [sum(1 for wk, s in wv if wk == lev and s == 1) for lev in (hi, lo)]
            Mm = [sum(1 for wk, s in wv if wk == lev and s == -1) for lev in (hi, lo)]
            R['E2'] = min(max(0, max(Pp[l], Mm[l]) - 2*min(Pp[l], Mm[l])) for l in (0, 1))
            R['E2b'] = min(abs(Pp[l] - Mm[l]) for l in (0, 1))
    return R

def enters(p, q1, q2, y, n):
    """does the short arc from vertex p toward y start into the angle of triangle (p,q1,q2) at p? (y = al p + be q1 + ga q2, be,ga>0)"""
    r = ker4in3(p, q1, q2, y, n)          # r0 p + r1 q1 + r2 q2 + r3 y = 0 -> y = -(r0 p + r1 q1 + r2 q2)/r3
    if 0 in r[1:]: raise Degenerate
    s3 = sg(r[3]); return sg(r[1]) == -s3 and sg(r[2]) == -s3

def blocked(P, i):
    rb = D(P, i-2, i-1, i, i+1) * D(P, i-2, i-1, i, i+2) < 0
    lb = D(P, i-2, i, i+1, i+2) * D(P, i-1, i, i+1, i+2) < 0
    if rb and lb:
        V = len(P)
        c = addv(scal(abs(D(P, i-2, i-1, i, i+2)), P[(i+1) % V]), scal(abs(D(P, i-2, i-1, i, i+1)), P[(i+2) % V]))
        cp = addv(scal(abs(D(P, i, i+1, i+2, i-1)), P[(i-2) % V]), scal(abs(D(P, i, i+1, i+2, i-2)), P[(i-1) % V]))
        l, m = coeff2(P[i % V], c, cp)
        db = (l > 0 and m > 0); db2 = (l == m)
        return rb, lb, db, db2
    return rb, lb, False, False
