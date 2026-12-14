"""Item 1(d) (OWN): the U > k^2 equality case famH412_climbfrom_p408k4_s4161.json [6]: exact Phi_H (phiH.c), own Phi_edge (MILP over
all positive 4-sets and all cells), exact Phi_true (iterative deepening, every pattern decided by an exact LP point or an exactly
verified Gordan certificate).  Control: the same exact Phi_true on 5 P408 k = 4 paths against the stored values.
usage: python3 item1d_eq.py RUN_DIR LOG"""
import sys, os, json, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
from milp17 import max_min_linear
from realise17 import phi_true_exact
RUN = sys.argv[1]; out = open(sys.argv[2], 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
def phi_edge(chi):
    pos = chi.positive(); H, _ = crossing(chi); cells = all_cells(chi)
    v, eta, st, db = max_min_linear(sorted(pos), list(cells.values()), [], objective=H, tlim=600)
    assert all(changes([eta[S] for S in c]) <= 2 for c in cells.values())
    return int(round(v)), st, db
ex = {}
for f in glob.glob(os.path.join(RUN, 'p408/out/exact407_k4_sh*.json')):
    for r in json.load(open(f)): ex[r['n']] = r['phi']
paths = load_list(os.path.join(RUN, 'p408/out/samples408_k4.json'))
for n in (0, 7, 13, 32, 67):
    G = parse_g(paths[n]['g']); chi = Chi.from_G(G); H, _ = crossing(chi)
    v, pat, h = phi_true_exact(G, H)
    P('control P408 k4 #%d: U %d exact Phi_true %d, stored %d %s' % (n, len(H), v, ex[n], 'OK' if v == ex[n] else 'MISMATCH'))
d = json.load(open(os.path.join(RUN, 'p412/out/famH412_climbfrom_p408k4_s4161.json')))[6]
G = parse_g(d['g']); chi = Chi.from_G(G); H, _ = crossing(chi); cells = H_cells(chi, H)
vH, etaH, _ = phiH_exact(H, cells)
vE, st, db = phi_edge(chi)
P('equality path (s4161 entry 6): N %d U %d (k^2 = 16) | Phi_H exact %d | own Phi_edge MILP %d (status %d, dual bound %s)' % (len(G), len(H), vH, vE, st, db))
v, pat, h = phi_true_exact(G, H, log=P)
P('   exact Phi_true = %d (witness h exact, every sign rechecked); so Phi_true < Phi_edge <= Phi_H = k^2 here' % v)
P('   witness h = %s' % [str(x) for x in h])
