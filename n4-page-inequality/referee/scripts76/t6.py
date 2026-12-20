"""T6 (P589-prep): joint minimum over spoke choices of Xi(s) + |K.Y0(s)| (short g arcs, Lemma-Q merged row), exact.
Per half: T_k(s_k,s_{k+1}), y_k(s_k,s_{k+1}) = K.(fan of g_k from o); both additive along the cycle.
DP over (s, Ysum) keeping min Xi. Reports per polygon: J = sum_halves min_s (Xi + |Y0|), Ymax = max_s |Y0| (both halves),
Xi_min, the rigorous bound floor(n/2)*c0/2, and x2 - (1/2 sum mu) for scale."""
import sys, random, json
sys.path.insert(0, '/home/claude/arch/review73/work')
from t73a import *
from qlib import crosscount
from r70 import halves, edges_of, aedges, I_tri, ntri
from selfq import AB_counts
def maxabs(v): return max(abs(t) for t in v)
def half_terms(P, H, js, n0, rng):
    n = len(H); HE = edges_of(H); sph = [vplane(P, j) for j in js]
    K = poly_edges(pert([neg(p) for p in H], rng, M=10**9, r=10))
    ys = [prim(gcross(sph[k-1], sph[k], n0)) for k in range(n)]
    beta = [crosscount(sph[k], K) for k in range(n)]; c0 = crosscount(n0, K)
    d = [I_tri(HE, ntri(P, j)) for j in js]
    o = prim(gcross(n0, (1, 2, 3, 5), (7, -1, 2, 3)))
    ov = {}; yv = {}
    for k in range(n):
        for sa in (1, -1):
            for sb in (1, -1):
                a = ys[k] if sa == 1 else neg(ys[k]); b = ys[(k+1) % n] if sb == 1 else neg(ys[(k+1) % n])
                if a == neg(b): raise Degenerate
                v, w = H[k], H[(k+1) % n]
                tris = [(v, w, b), (v, b, a)]          # fan of Q_k with SHORT g = (a,b): boundary v->w->b->a->v
                T = chain_int(K, tris) + d[k]
                ov[(k, sa, sb)] = max(0, 2*abs(T) - beta[k]); yv[(k, sa, sb)] = chain_int(K, [(o, a, b)])
    lk = lk_fan(HE, K)
    return n, ov, yv, c0, lk, sum(d)
def dp(n, ov, yv):
    best = None; ymax = 0; ximin = None
    for s0 in (1, -1):
        st = {(s0, 0): 0}
        for k in range(n):
            nst = {}
            for (sa, ys_), xi in st.items():
                for sb in ((1, -1) if k < n-1 else (s0,)):
                    key = (sb, ys_ + yv[(k, sa, sb)]); val = xi + ov[(k, sa, sb)]
                    if key not in nst or val < nst[key]: nst[key] = val
            st = nst
        for (sb, ysum), xi in st.items():
            J = xi/2 + abs(ysum); best = J if best is None else min(best, J)
            ymax = max(ymax, abs(ysum)); ximin = xi/2 if ximin is None else min(ximin, xi/2)
    return best, ymax, ximin
def analyse(P, rng):
    V = len(P); A, B = AB_counts(P); mu = [min(x, y) for x, y in zip(A, B)]
    G = edges_of(P); sk = [(P[j-1], P[(j+1) % V]) for j in range(V)]; x2 = lk_fan(G, aedges(sk))
    jb = min(range(V), key=lambda j: mu[j])
    n0 = addv(scal(10**5, vplane(P, jb)), rand_vec(rng, maxabs(vplane(P, jb))))
    ev, od = halves(P); J = 0; Ym = 0; Xm = 0; bnd = 0
    for H, par in ((ev, 1), (od, 0)):
        js = [(2*k + 1) % V for k in range(V//2)] if par == 1 else [(2*k + 2) % V for k in range(V//2)]
        n, ov, yv, c0, lk, sd = half_terms(P, H, js, n0, rng)
        b_, ym, xm = dp(n, ov, yv); J += b_; Ym += ym; Xm += xm; bnd += (n//2) * c0 / 2
    return {'V': V, 'b': sum(B)/2, 'Smu': sum(mu), 'mumin': mu[jb], 'x2': x2, 'J': J, 'Ymax': Ym, 'Ximin': Xm, 'Ybound': bnd}
if __name__ == '__main__':
    from polys import collection
    from r69 import rec, screw, randP
    from dbl import doubled
    rng = random.Random(int(sys.argv[1])); part, nparts = int(sys.argv[2]), int(sys.argv[3])
    L = [(l, P) for l, P in collection(rng, nrand=3) if len(P) % 2 == 0]
    L += [(f'screwE{V}', screw(V, V//2-1, V//2-2, rng)) for V in (24, 32, 40, 48)]
    L += [(f'dblrec{n}', doubled(n, n, rng, 1e-2, 'next', base=rec(n, rng))) for n in (13, 15, 19, 23)]
    L += [(f'recpad{V}', rec(V-1, rng) + [rand_vec(rng, 10**6)]) for V in (16, 24, 32)]
    for i, (lab, P) in enumerate(L):
        if i % nparts != part: continue
        try: r = analyse(P, rng)
        except (Degenerate, AssertionError) as e: print(json.dumps({'lab': lab, 'err': str(e)}), flush=True); continue
        r['lab'] = lab; print(json.dumps(r), flush=True)
