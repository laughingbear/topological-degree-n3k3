"""Tests (1) lune identity, (4) Lemma S0, (5) Theorems T and S chains & bounds, on given polygons."""
import sys, random
from fractions import Fraction as Fr
from t73lib import *
from r70 import halves, skip_poly
def pert(P, rng, M=10**9, r=1000): return [tuple(M*x + rng.randint(-r, r) for x in p) for p in P]
def vplane(P, j): return prim(gcross(P[j-1], P[j], P[(j+1) % len(P)]))
def lune_test(P, K, rng):
    V = len(P); G = poly_edges(P); aG = [(neg(u), neg(v)) for u, v in G]; KE = poly_edges(K)
    tris = []
    for j in range(V):
        pj, pp, pm = P[j], P[(j+1) % V], P[j-1]
        c = addv(addv(scal(rng.randint(1, 9), pp), scal(-rng.randint(1, 9), pm)), scal(rng.randint(-9, 9), pj))
        poly = [pj, pp, neg(pj), neg(pm)]
        tris += [(c, poly[t], poly[(t+1) % 4]) for t in range(4)]
    return lk_fan(G, KE) - lk_fan(aG, KE), chain_int(KE, tris)
def split_test(H, K, nS, Hchains=None, mode='T', sph=None, z0=None):
    """returns dict; mode T: H=Gamma with vertex spheres; mode S: sph = edge-sphere normals."""
    HE, KE = poly_edges(H), poly_edges(K)
    sp = split_K(K, nS)
    if sp is None: return None
    Kp, Km, Lam, r = sp
    lk = lk_fan(HE, KE); lkp = lk_fan(HE, Kp); lkm = lk_fan(HE, Km)
    if z0 is None: z0 = prim(gcross(nS, (3, 1, -4, 1), (5, 9, -2, 6)))
    E, m = E_sigma(H, Lam, nS, z0)
    n = len(H)
    R = {'lk': lk, 'lkp': lkp, 'lkm': lkm, 'E': E, 'm': m, 'r': r, 'res': lk - lkp - lkm}
    if mode == 'T': spheres = [vplane(H, j) for j in range(n)]
    else: spheres = sph
    R['cnt'] = [ncross(spheres[j], KE) for j in range(n)]
    out = {}
    for s, Ks, lks in ((1, Kp, lkp), (-1, Km, lkm)):
        ch = T_chains(H, nS, s) if mode == 'T' else S_chains(H, spheres, nS, s)
        tot = 0; ok = True; excess = -10**9
        for j, T in ch.items():
            v = chain_int(Ks, T); tot += v
            c = ncross(spheres[j], Ks)
            excess = max(excess, 2*abs(v) - c)
        out[s] = (tot == lks, excess)
        R['cnt%+d' % s] = [ncross(spheres[j], Ks) for j in range(n)]
    R['chain_ok'] = out[1][0] and out[-1][0]; R['perj_excess'] = max(out[1][1], out[-1][1])
    # crossing lemma: #(K~+ cap S_j) <= beta_j^+ + o_j^-, o_j^- <= min(beta_j^-, r)
    bp = [ncross_side(spheres[j], KE, nS, 1) for j in range(n)]; bm = [ncross_side(spheres[j], KE, nS, -1) for j in range(n)]
    R['bp'], R['bm'] = bp, bm
    R['cross_ok'] = all(R['cnt+1'][j] <= bp[j] + min(bm[j], r) and R['cnt-1'][j] <= bm[j] + min(bp[j], r) for j in range(n))
    # side of each vertex / edges crossing Sigma
    sv = [side(nS, v) for v in H]
    if mode == 'T':
        bound = Fr(sum(R['cnt']), 2)
        # refined: sum over vertices of 1/2 #(K~_side cap S_j)
        R['refined'] = Fr(sum(R['cnt+1'][j] if sv[j] == 1 else R['cnt-1'][j] for j in range(n)), 2)
    else:
        J = [j for j in range(n) if sv[j] != sv[(j+1) % n]]
        bound = Fr(sum(R['cnt']), 2) + sum(min(Fr(R['cnt'][j], 2), r) for j in J)
        R['refined'] = sum(Fr(R['cnt+1'][j], 2) for j in range(n) if sv[j] == 1 or sv[(j+1) % n] == 1) + \
                       sum(Fr(R['cnt-1'][j], 2) for j in range(n) if sv[j] == -1 or sv[(j+1) % n] == -1)
        R['J'] = len(J)
    R['bound'] = bound
    return R
