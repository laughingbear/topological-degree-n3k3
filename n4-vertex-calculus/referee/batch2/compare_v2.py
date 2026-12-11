"""Compare my exact enumeration with the package's v2 enumerator (p331_exact2.all_cells) on a map; LP-verify all my cells
(or a sample) and the symmetric difference. Usage: python3 compare_v2.py map.npy [lp_all]   (scipy needed; run without -I)"""
import sys, time, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1, '/home/claude/pkg/batch2-review-2026-12-10/code/p331')
from exact_enum import enumerate_cells, evaluate
import p331_exact2 as P
from scipy.optimize import linprog
fn = sys.argv[1]; C = np.load(fn); C = C / np.linalg.norm(C, axis=1)[:, None]; V = len(C)
res = enumerate_cells(C, log=print); Np, Nf, Npr, FACE, PAT, pos = evaluate(C, res, log=print)
S = P.setup(V); Nrm, cells = P.all_cells(C, S)
# their TRI order is sorted frozensets by sorted key -> same as my sorted tuples? check
mine_T = res['T']; theirs_T = [tuple(sorted(t)) for t in S[1]]
assert mine_T == theirs_T, "triangle orders differ"
# orientation of their normals vs mine may differ by sign per hyperplane: align
Hf = res['Hf']; flip = np.sign(np.einsum('ij,ij->i', Hf, Nrm)).astype(np.int8)
theirs = {tuple((np.array(k, dtype=np.int8) * flip).tolist()) for k in cells}
mine = {tuple(c.tolist()) for c in res['cells']}
print(f"mine {len(mine)}, theirs {len(theirs)}, common {len(mine & theirs)}, only mine {len(mine - theirs)}, only theirs {len(theirs - mine)}")
def realisable(sv):
    r = linprog(np.zeros(4), A_ub=-(np.array(sv)[:, None] * Hf / np.linalg.norm(Hf, axis=1)[:, None]), b_ub=-np.ones(len(Hf)) * 1e-6,
                bounds=[(-1, 1)] * 4, method="highs")
    return r.status == 0
for sv in list(mine - theirs):
    i = [tuple(c.tolist()) for c in res['cells']].index(sv)
    print(f"  only-mine cell: LP realisable {realisable(sv)}; N={Np[i]} N_fix={Nf[i]} N'={Npr[i]}")
for sv in list(theirs - mine)[:10]:
    print(f"  only-theirs cell: LP realisable {realisable(sv)}")
if len(sys.argv) > 2:
    t0 = time.time(); ok = sum(realisable(tuple(c.tolist())) for c in res['cells'])
    print(f"LP-realisable cells among mine: {ok}/{len(res['cells'])} [{time.time()-t0:.0f}s]")
