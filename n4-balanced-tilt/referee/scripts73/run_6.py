"""(6): on records / doubled records: min over sampled Sigma of #(Gamma cap Sigma), mu_min/V, E distribution (T, K=-Gamma), per-half beta_min."""
import sys, random
from fractions import Fraction as Fr
from t73a import *
from r69 import rec, screw
from dbl import doubled
from r70 import halves, AB_counts, crossings
rng = random.Random(6)
def maxabs(v): return max(abs(t) for t in v)
def tilt(n): return addv(scal(10**4, n), rand_vec(rng, maxabs(n)))
cases = [('rec%d' % V, rec(V, rng)) for V in (9, 21)] + [('dblfull%d' % n, doubled(n, n, rng, 1e-2, 'next', base=rec(n, rng))) for n in (9, 11)] + [('screwE%d' % V, screw(V, V//2-1, V//2-2, rng)) for V in (16, 20)]
for lab, P in cases:
    V = len(P); A, B = AB_counts(P); mu = [min(a, b) for a, b in zip(A, B)]
    G = poly_edges(P); K = pert([neg(p) for p in P], rng)
    sigs = [rand_vec(rng, 10**6) for _ in range(150)] + [tilt(vplane(P, j)) for j in range(V)]
    cr = []; Es = []; fav = 0; nE = 0
    for k, nS in enumerate(sigs):
        try:
            c = ncross(nS, G); cr.append(c)
            if k % 3 == 0 or k >= 150:
                R = split_test(P, K, nS, mode='T')
                if R is None: continue
                nE += 1; Es.append(R['E'])
                # favourable: lk and Fable's E_F = -E_mine of the same sign (so that |lk| <= |lk + E_F| <= bound)
                if R['lk'] * (-R['E']) >= 0: fav += 1
        except Degenerate: pass
    x = lk_fan(G, [(neg(u), neg(v)) for u, v in G])
    line = f'{lab}: V={V} x={x} sumA/2={sum(A)/2} b={sum(B)/2} mu_min/V={min(mu)/V:.3f} Smu={sum(mu)}  min_Sigma #(G cap Sigma) (sampled)={min(cr)} (random-only min {min(cr[:150])})'
    line += f'  E over {nE} Sigma: min {min(Es)} max {max(Es)} mean {sum(Es)/len(Es):.1f}; favourable-sign fraction {fav/nE:.2f}'
    if V % 2 == 0:
        ev, od = halves(P)
        be = [crossings(P, (2*k+1) % V, poly_edges(ev)) for k in range(V//2)]
        line += f'  beta_min(ev)={min(be)} sum beta(ev)={sum(be)}'
    print(line, flush=True)
