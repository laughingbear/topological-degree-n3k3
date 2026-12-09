# P322 (2026-12-09, Fable 5.2): the PENTAGON chain. The fan of the octagon from 0 = fan of pentagon (0,1,2,3,4) [rows 1-3] + fan of
# pentagon (0,4,5,6,7) [rows 4-6]; so a rung-3 column gain is the sum of two pentagon column gains, and the hexagon's = pentagon + row 4.
# Pentagon chain: states = the 3,840 GP sign maps on the 4-subsets of {0,1,2,3,4,J}; step = GP sign map on {0,...,4,J,K};
# weight = exact signed sinks of rows 1-3 (best extension). This is the array W.max(-1) ("plain") of the referee's rebuilt rung-2
# chain (n4-linking-bounds/referee/scripts/c6_chain_own.py, numpy only), i.e. that chain WITHOUT its row-4 term.
# Output: L_5(k) = free-start maximum of k consecutive columns, k = 1..40, and the potential for (w - 1).
import numpy as np, time, os
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, 'c6_chain_own.py')).read()
t0 = time.time(); exec(src[:src.index("# chain on (state, beta)")].replace("\\{", "{"))
NEG = -10**6; Pm = W.max(-1).astype(np.int64); Pm[Pm == -9] = NEG
print('pentagon chain: states', NS, 'transitions', int((Pm > NEG).sum()), 'weights', dict(zip(*[x.tolist() for x in np.unique(Pm[Pm > NEG], return_counts=True)])), f'[{time.time()-t0:.0f}s]')
def mp(v, Mx):
    out = np.full(Mx.shape[1], NEG, np.int64)
    for lo in range(0, Mx.shape[0], 512): out = np.maximum(out, (v[lo:lo+512, None] + Mx[lo:lo+512]).max(0))
    return np.maximum(out, NEG)
f = np.zeros(NS, np.int64); L = []
for k in range(1, 41): f = mp(f, Pm); L.append(int(f.max()))
print('L_5(k), k = 1..40:', L); print('L_5(k) - k:', sorted(set(L[k-1] - k for k in range(1, 41))))
P1 = np.where(Pm > NEG, Pm - 1, NEG); phi = np.zeros(NS, np.int64); it = 0
while True:
    p2 = np.maximum(phi, mp(phi, P1)); it += 1
    if (p2 == phi).all(): print(f'potential for (w - 1), free start: FIXED POINT after {it} sweeps; values', dict(zip(*[x.tolist() for x in np.unique(phi, return_counts=True)]))); break
    phi = p2
    if it > 300 or phi.max() > 40: print('RUNAWAY', it, int(phi.max())); break
# certificate check: phi >= 0 and phi[t] >= phi[s] + w(s,t) - 1 on every transition  =>  every k-step walk has sum of w <= k + max(phi) - 0
viol = 0
for lo in range(0, NS, 512): viol += int(((phi[lo:lo+512, None] + P1[lo:lo+512] > phi[None, :]) & (P1[lo:lo+512] > NEG)).sum())
print('potential inequality violated on', viol, 'transitions; max phi =', int(phi.max()), '=> L_5(k) <= k +', int(phi.max()), 'for every k')
