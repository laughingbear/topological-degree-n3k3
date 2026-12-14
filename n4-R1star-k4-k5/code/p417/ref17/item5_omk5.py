"""Item 5 extra (OWN): Phi_OM at k = 5 with the extended (pattern-selection) formulation, which P414 could not reach with no-good rows.
P408 k = 5 paths with U > k^2 (first 10 by index) and Theorem C k = 5: own Phi_OM, own Phi_edge, stored exact Phi_true (batch-16
reproduced).  Evidence for (E'): Phi_OM <= k^2.  MILP values are floating point; each optimum is rechecked exactly on every 5-set table.
usage: python3 item5_omk5.py RUN_DIR LOG"""
import sys, os, json, glob, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
from realise17 import cramer
from om17 import all_tables, check_om, om_milp
from milp17 import max_min_linear
RUN = sys.argv[1]; out = open(sys.argv[2], 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
ex = {}
for f in glob.glob(os.path.join(RUN, 'p408/out/exact407_k5_sh*.json')):
    for r in json.load(open(f)): ex[r['n']] = r
paths = load_list(os.path.join(RUN, 'p408/out/samples408_k5.json'))
todo = [(n, parse_g(d['g'])) for n, d in enumerate(paths) if ex.get(n, {}).get('U', 0) > 25][:10]
P('# P408 k = 5 paths with U > 25 (first 10): %s' % [n for n, _ in todo])
for n, G in todo:
    t0 = time.time(); N = len(G); chi = Chi.from_G(G); pos = chi.positive(); H, _ = crossing(chi); cells = list(all_cells(chi).values())
    tabs = all_tables(G); sg = {S: (1 if cramer(G, S)[0] > 0 else -1) for S in pos}
    v, sig, st, db = om_milp(N, tabs, objective={S: H[S] * sg[S] for S in H}, tlim=600)
    eta = {S: sg[S] * sig[S] for S in pos} if sig else None
    ve, _, ste, dbe = max_min_linear(sorted(pos), cells, [], objective=H, tlim=600)
    P('P408 k5 #%d: U %d | Phi_true %d | own Phi_edge %s (st %d) | own Phi_OM %s (st %d, dual bound %s; tables violated %s, edge-rule max changes %s) | k^2 25 | %.0f s'
      % (n, len(H), ex[n]['phi'], round(ve), ste, round(v) if v is not None else None, st, db, check_om(tabs, sig) if sig else None,
         max(changes([eta[S] for S in c]) for c in cells) if eta else None, time.time() - t0))
