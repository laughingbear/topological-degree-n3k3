"""All quantities of the P575 reply for one polygon Gamma (list of int 4-vectors), computed exactly."""
from core import *

def tilde_edges(P):
    V = len(P)
    E = []
    for j in range(V):
        p, q = P[j], P[(j+1) % V]
        E.append((p, neg(q)))      # -I_4(j)
        E.append((neg(p), q))      # -I_2(j)
    return E

def tilde_vertices_perturbed(P, rng, M, r):
    """perturbed Gamma~ : perturb each of the 2V vertices +-p_j independently"""
    V = len(P)
    pert = {}
    for j in range(V):
        for s in (1, -1):
            pert[(j, s)] = tuple(M*s*x + rng.randint(-r, r) for x in P[j])
    E = []
    for j in range(V):
        k = (j+1) % V
        E.append((pert[(j, 1)], pert[(k, -1)]))
        E.append((pert[(j, -1)], pert[(k, 1)]))
    return E

def circle_edges(P, j):
    V = len(P); p, q = P[j], P[(j+1) % V]
    return [(p, q), (q, neg(p)), (neg(p), neg(q)), (neg(q), p)]

def lune_sums(P, A):
    """Sum_j I(A,S_j^+), Sum_j I(A,S_j^-), Sum_j I(A,W_j), list of #(A cap P_j); orientation sign det(p_{j-1},p_j,p_{j+1},a1)."""
    V = len(P); Sp = Sm = 0; cnt = []; maxp = maxm = maxw = 0
    for j in range(V):
        bm, b0, bp = P[j-1], P[j], P[(j+1) % V]
        cj = 0; sp = sm = 0
        for (a0, a1) in A:
            d0, d1 = det4(bm, b0, bp, a0), det4(bm, b0, bp, a1)
            if d0 == 0 or d1 == 0:
                raise Degenerate
            if sg(d0) == sg(d1):
                continue
            cj += 1
            r = ker5([a0, a1, bm, b0, bp])
            if 0 in r:
                raise Degenerate
            if sg(r[0]) != sg(r[1]):
                raise AssertionError("crossing without positive combination?")
            s0 = sg(r[0])
            if sg(r[2]) == -s0 and sg(r[4]) == -s0:
                sp += sg(d1)
            elif sg(r[2]) == s0 and sg(r[4]) == s0:
                sm += sg(d1)
        Sp += sp; Sm += sm; cnt.append(cj)
        assert 2*abs(sp) <= cj and 2*abs(sm) <= cj and 2*abs(sp+sm) <= cj
    return Sp, Sm, cnt

def AB_counts(P):
    V = len(P); A = []; B = []
    for j in range(V):
        bm, b0, bp = P[j-1], P[j], P[(j+1) % V]
        a = b = 0
        for i in range(V):
            if (i - (j-2)) % V in (0, 1, 2, 3):
                continue
            s1 = sg(det4(bm, b0, bp, P[i])); s2 = sg(det4(bm, b0, bp, P[(i+1) % V]))
            if s1 == 0 or s2 == 0: raise Degenerate
            if s1 != s2: a += 1
            else: b += 1
        A.append(a); B.append(b)
    return A, B

ARC = None
def type_count(P, c):
    """for each non-adjacent pair {i,j}: arc indices (a,b) in {1..4}^2 of the cone containing c; signed group totals."""
    V = len(P); T = {}; counts = {}
    for i in range(V):
        Ci = circle_edges(P, i)
        for j in range(i+2, V):
            if (j+1) % V == i:
                continue
            Cj = circle_edges(P, j)
            eps = sg(det4(P[i], P[(i+1) % V], P[j], P[(j+1) % V]))
            hits = []
            for a in range(4):
                for b in range(4):
                    d = det4(Ci[a][0], Ci[a][1], Cj[b][0], Cj[b][1])
                    assert sg(d) == eps
                    if in_cone4(c, (Ci[a][0], Ci[a][1], Cj[b][0], Cj[b][1])):
                        hits.append((a+1, b+1))
            assert len(hits) == 1, hits
            a, b = hits[0]
            key = tuple(sorted((a, b)))
            g = ('11' if key == (1, 1) else '33' if key == (3, 3) else '13' if key == (1, 3) else
                 'ee' if a % 2 == 0 and b % 2 == 0 else 'mix')
            T[g] = T.get(g, 0) + eps; counts[g] = counts.get(g, 0) + 1
    return T, counts

def analyse(P, rng, M=10**12, r=1000, apex=None, do_types=True):
    V = len(P)
    G = poly_edges(P); aG = poly_edges([neg(p) for p in P]); Gt = tilde_edges(P)
    G1 = poly_edges(perturb(P, rng, M, r))
    Gt1 = tilde_vertices_perturbed(P, rng, M, r)
    x = lk_fan(G, aG)
    y = lk_fan(G1, G)
    z = lk_fan(G1, Gt)
    wt = lk_fan(Gt1, Gt)
    lGa = lk_fan(G1, aG)
    Sp, Sm, cnt1 = lune_sums(P, G1)
    A, B = AB_counts(P)
    # circle identity with Gt1
    circ = sum(lk_fan(Gt1, circle_edges(P, j)) for j in range(V))
    lGt_G = lk_fan(Gt1, G); lGt_aG = lk_fan(Gt1, aG)
    _, _, cntt = lune_sums(P, Gt1)
    res = dict(V=V, x=x, y=y, z=z, wt=wt, lG1aG=lGa, Sp=Sp, Sm=Sm, A=A, B=B, cnt1=cnt1, cntt=cntt,
               circ=circ, lGtG=lGt_G, lGtaG=lGt_aG)
    res['a'] = sum(cnt1) / 2; res['b'] = sum(B) / 2
    if do_types:
        c = apex or rand_vec(rng, 10**9)
        T, cnts = type_count(P, c)
        res['T'] = T; res['Tcnt'] = cnts
    return res
