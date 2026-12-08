# Referee B5 (P296): the rung-j middle law in F_R + the two P293 6-sets per column, k columns from J = R+2, own encoder.
#   python3 b5_rung3_law.py R kmin kmax [variant] [which]
#   variant: full (default; every 6-subset of {0..R}+{c,c+1}) | p291 | views ;  which: 12 (default, both sets) | 1 | 2 | 0 (none)
# Prints, for each k: max total gain (searched downwards from L+2 so that both "> L UNSAT" and "= L SAT" are explicit).
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, sys_FR, sys_two_sets, max_total, Lj
R, k0, k1 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); variant = sys.argv[4] if len(sys.argv) > 4 else "full"
which = tuple(int(ch) for ch in (sys.argv[5] if len(sys.argv) > 5 else "12") if ch != "0"); J = R + 2; j = R // 2
for k in range(k0, k1 + 1):
    t0 = time.time(); cols = list(range(J, J + k)); e = Enc(); sys_FR(e, R, cols, variant); sys_two_sets(e, R, cols, which)
    L = Lj(j, k); g, log = max_total(e, R, cols, hi=min(L + 2, j * k))
    d = dict(log)
    print(f"R={R} F_R[{variant}] + sets {which} k={k}: L={L}  gain>=L {'SAT' if d.get(L) else ('UNSAT' if L in d else 'not reached')}"
          f"  gain>=L+1 {'SAT' if d.get(L + 1) else ('UNSAT' if (L + 1) in d else ('impossible (> j k)' if L + 1 > j * k else '?'))}"
          f"  max={g}  queries {log}  [{time.time()-t0:.0f}s]", flush=True)
