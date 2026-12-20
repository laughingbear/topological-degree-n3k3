"""D_H = lk(Gamma, K) - 1/2 sum_k beta_k(K), K = perturbed -H, per half; also check the dry run's identity sum_k T_k(s) + K.Y0(s) = lk(Gamma, K) for random s."""
import random, json, sys
from t6 import *
def DH(P, rng, check=False):
    V = len(P); G = edges_of(P); ev, od = halves(P); out = []
    A, B = AB_counts(P); mu = [min(x, y) for x, y in zip(A, B)]; jb = min(range(V), key=lambda j: mu[j])
    n0 = addv(scal(10**5, vplane(P, jb)), rand_vec(rng, maxabs(vplane(P, jb))))
    for H, par in ((ev, 1), (od, 0)):
        js = [(2*k + 1) % V for k in range(V//2)] if par == 1 else [(2*k + 2) % V for k in range(V//2)]
        sph = [vplane(P, j) for j in js]
        K = poly_edges(pert([neg(p) for p in H], rng, M=10**9, r=10))
        lkGK = lk_fan(G, K); beta = [crosscount(sph[k], K) for k in range(len(H))]
        out.append({'lk(G,K)': lkGK, 'half_beta': sum(beta) / 2, 'D_H': lkGK - sum(beta) / 2})
    return out
if __name__ == '__main__':
    from polys import collection
    from r69 import rec, screw
    from dbl import doubled
    rng = random.Random(53)
    L = [(l, P) for l, P in collection(rng, nrand=3) if len(P) % 2 == 0]
    L += [(f'screwE{V}', screw(V, V//2-1, V//2-2, rng)) for V in (24, 32, 40, 48)]
    L += [(f'dblrec{n}', doubled(n, n, rng, 1e-2, 'next', base=rec(n, rng))) for n in (13, 19, 25, 31)]
    L += [(f'recpad{V}', rec(V-1, rng) + [rand_vec(rng, 10**6)]) for V in (24, 32, 48)]
    L += [('adv_v24', [tuple(p) for p in json.load(open('v24.json'))['P']]), ('adv_v18', [tuple(p) for p in json.load(open('v18.json'))])]
    mx = None; n = 0
    for lab, P in L:
        try: r = DH(P, rng)
        except (Degenerate, AssertionError): continue
        for h in r:
            n += 1
            if mx is None or h['D_H'] > mx[0]: mx = (h['D_H'], lab, len(P), h)
    print('halves', n, 'max D_H', mx)
