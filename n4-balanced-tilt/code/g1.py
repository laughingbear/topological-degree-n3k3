"""A46 groundwork (P587-prep): exact checks of the balanced Theorem-S row and explicit O(V) constant.
Claims tested (V even): for each half H and EVERY j, #(H cap tilt(P_j)) <= mu_j + 3;
  |x(H)| <= 1/2 sum_{own j} (beta_j+3) + 3 m^2,  2m = min_j #(H cap tilt P_j) (global best plane);
  |x2| <= sum mu + 2V + 1.5 mu_min^2 + 9 mu_min + 13.5  and  |x2| <= 2b + 6 b^2/V^2 + 6.5V.
V odd: #(G2 cap tilt P_j) <= 2 mu_j + 5; |x(G2)| <= 1/2 sum(beta_j+5) + 3m^2; |x2| <= 2b + 6b^2/V^2 + 5.5V."""
import sys, random, json
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
from fractions import Fraction as Fr
from t73a import *
from r70 import halves, skip_poly, crossings, edges_of, aedges, I_tri, ntri
from r69 import rec, screw, randP
from selfq import AB_counts
from polys import collection
seed = int(sys.argv[1]); part = int(sys.argv[2]); nparts = int(sys.argv[3])
rng = random.Random(seed)
def maxabs(v): return max(abs(t) for t in v)
def tilt(n): return addv(scal(10**5, n), rand_vec(rng, maxabs(n)))
def run(lab, P):
    V = len(P); A, B = AB_counts(P); mu = [min(x, y) for x, y in zip(A, B)]; b = Fr(sum(B), 2); Smu = sum(mu)
    G = edges_of(P); x = lk_fan(G, aedges(G)); sk = [(P[j-1], P[(j+1) % V]) for j in range(V)]
    x2 = lk_fan(G, aedges(sk)); mumin = min(mu)
    out = {'lab': lab, 'V': V, 'x': x, 'x2': x2, 'b': float(b), 'Smu': Smu, 'mumin': mumin}
    if V % 2 == 0:
        ev, od = halves(P); res = []
        worst_tilt = -99; worst_S = None
        for H, par in ((ev, 1), (od, 0)):    # f_j in ev iff j odd
            HE = edges_of(H); xh = lk_fan(HE, aedges(HE))
            cr = []
            for j in range(V):
                for _ in range(2):
                    c = ncross(tilt(vplane(P, j)), HE); cr.append(c)
                    worst_tilt = max(worst_tilt, c - mu[j] - 3)
            m2 = min(cr); own = [j for j in range(V) if j % 2 == par]
            beta = [crossings(P, j, HE) for j in own]
            bound = Fr(sum(beta) + 3 * len(own), 2) + Fr(3 * m2 * m2, 4)
            res.append((xh, float(bound), m2))
            worst_S = max(worst_S if worst_S is not None else -10**9, abs(xh) - bound)
        out.update({'xev': res[0][0], 'xod': res[1][0], 'tilt_excess': worst_tilt, 'S_excess': float(worst_S),
                    'two_m': [res[0][2], res[1][2]]})
        e1 = abs(x2) - (Smu + 2 * V + Fr(3, 2) * mumin**2 + 9 * mumin + Fr(27, 2))
        e2 = abs(x2) - (2 * b + 6 * b * b / V**2 + Fr(13, 2) * V)
    else:
        Q2 = skip_poly(P); E2 = edges_of(Q2); xg = lk_fan(E2, aedges(E2)); cr = []; worst_tilt = -99
        for j in range(V):
            for _ in range(2):
                c = ncross(tilt(vplane(P, j)), E2); cr.append(c); worst_tilt = max(worst_tilt, c - 2 * mu[j] - 5)
        m2 = min(cr); beta = [crossings(P, j, E2) for j in range(V)]
        bound = Fr(sum(beta) + 5 * V, 2) + Fr(3 * m2 * m2, 4)
        out.update({'xG2': xg, 'tilt_excess': worst_tilt, 'S_excess': float(abs(xg) - bound), 'two_m': m2})
        e1 = abs(x2) - (Smu + Fr(7, 4) * V + Fr(3, 2) * mumin**2 + Fr(15, 2) * mumin + Fr(75, 8))
        e2 = abs(x2) - (2 * b + 6 * b * b / V**2 + Fr(11, 2) * V)
    out['x2_excess_fine'] = float(e1); out['x2_excess_final'] = float(e2)
    return out
L = collection(rng, nrand=4)
big = [(f'rec{V}', rec(V, rng)) for V in (25, 31)] + [(f'screwE{V}', screw(V, V//2-1, V//2-2, rng)) for V in (24, 30)]
L = L + big
for i, (lab, P) in enumerate(L):
    if i % nparts != part: continue
    try: r = run(lab, P)
    except Degenerate: print(json.dumps({'lab': lab, 'degenerate': True}), flush=True); continue
    print(json.dumps(r), flush=True)
