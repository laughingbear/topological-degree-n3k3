# Referee B1: k-column maxima, rows 1..R (R = 2j), columns J = R+2 .. J+k-1, free left context.
#   python3 b1_middle_law.py allgp R k [extra]     ALL 3-term GP on V = J + k + 1 + extra points (record: extra = 1; minimal: extra = 0)
#   python3 b1_middle_law.py FR R k variant        anchor relaxation F_R, variant full | p291 | views
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, sys_allgp, sys_FR, max_total, Lj
mode, R, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); J = R + 2; cols = list(range(J, J + k)); j = R // 2
t0 = time.time(); e = Enc()
if mode == "allgp":
    extra = int(sys.argv[4]) if len(sys.argv) > 4 else 1; V = J + k + 1 + extra; sys_allgp(e, V); tag = f"ALL GP V={V}"
else:
    variant = sys.argv[4]; sys_FR(e, R, cols, variant); tag = f"F_R[{variant}]"
nrel = e.nrel
g, log = max_total(e, R, cols)
print(f"{tag} rung {j} (R={R}) k={k}: max total gain = {g}  formula L_j(k) = {Lj(j, k)}  "
      f"[{'=' if g == Lj(j, k) else 'DIFFERS'}]  queries {log}  relations {nrel}  [{time.time()-t0:.0f}s]", flush=True)
