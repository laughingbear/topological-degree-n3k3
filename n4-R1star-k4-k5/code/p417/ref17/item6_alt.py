"""Item 6 (OWN): Theorem C configuration (own construction) is the alternating oriented matroid up to the reorientation (-1)^i:
chi(a,b,c) * (-1)^(a+b+c) is constant over all triples (exact signs).  Also: the zigzag g_i = (-1)^i (1, i, i^2) used by Duet's t3 has
the same chirotope up to a global sign, and U = k^2 for both (so Sum iota eta <= U = k^2 trivially on this configuration).
usage: python3 item6_alt.py LOG"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
out = open(sys.argv[1], 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n')
for k in range(2, 9):
    G = thmC_G(k); N = len(G); chi = Chi.from_G(G)
    vals = {chi.tab[t] * (-1) ** sum(t) for t in chi.tab}
    Z = [tuple(Fr((-1) ** i) * x for x in (1, i, i * i)) for i in range(N)]; chz = Chi.from_G(Z)
    same = all(chi.tab[t] == chz.tab[t] for t in chi.tab); opp = all(chi.tab[t] == -chz.tab[t] for t in chi.tab)
    H, _ = crossing(chi); Hz, _ = crossing(chz)
    import math
    mind = min(abs(float(det3(G[a], G[b], G[c]))) for a, b, c in itertools.combinations(range(N), 3))
    P('k %d N %2d: chi*(-1)^(a+b+c) takes values %s -> %s; zigzag chirotope = %s; U %d (zigzag U %d) = k^2 %s; min |det| %.2e'
      % (k, N, vals, 'ALTERNATING up to (-1)^i' if len(vals) == 1 else 'NOT alternating', 'same' if same else ('negated' if opp else 'DIFFERENT'),
         len(H), len(Hz), len(H) == k * k, mind))
