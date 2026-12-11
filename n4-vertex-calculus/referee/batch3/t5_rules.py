"""N4 spot-check: simple local selection rules on the 17 maps (the record's list = my 18 minus adv_V19; s603 = the P343
counterexample, counted as in the record).  Success on a map = every vertex picked by the rule (ties included) has fx <= 1;
also reported with ties resolved favourably (any picked vertex has fx <= 1)."""
import sys, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/'
MAPS17 = ['p339/flat_V9_random_s1_or', 'p339/flat_V11_random_s3_or', 'p339/flat_V13_random_s5_or', 'p339/flat_V15_anneal_s24_or',
          'p339/flat_V17_resume_s42_or', 'p339/flat_V19_resume_s61_or', 'p337/v3_V13_s31_dmin14', 'p337/v2_V13_s12_thmc',
          'p343/V11_nearext_p339_or', 'p344/V11_s601', 'p344/V11_s602', 'p344/V11_s603_fromCE', 'p344/V13_s604', 'p344/V13_s605',
          'p344/V15_s606', 'p344/V15_s607', 'p344/V17_s608']
rng = np.random.default_rng(1)
rules = {'argmin maxrow': lambda S, w, C, v: S['WfixP'].max(), 'argmin fixQ': lambda S, w, C, v: S['fixQ'],
         'argmax w_v': lambda S, w, C, v: -w, 'argmin fixP+fixQ': lambda S, w, C, v: S['fixP'] + S['fixQ'],
         'argmax cos(C_{v-1},C_{v+1})': lambda S, w, C, v: -(C[(v - 1) % len(C)] @ C[(v + 1) % len(C)])}
succ_all = {r: 0 for r in rules}; succ_any = {r: 0 for r in rules}
for name in MAPS17:
    C = orient(np.load(PK + name + '.npy')); V = len(C)
    S = [vertex_stats(C, v) for v in range(V)]; w = [link_degree(C, v, rng=rng) for v in range(V)]; fx = [s['fx'] for s in S]
    for r, f in rules.items():
        vals = np.array([f(S[v], w[v], C, v) for v in range(V)], float); picked = np.flatnonzero(vals == vals.min())
        succ_all[r] += all(fx[v] <= 1 for v in picked); succ_any[r] += any(fx[v] <= 1 for v in picked)
for r in rules: print(f"  {r:28s}: success (all tied picks fx<=1) {succ_all[r]}/17; (some tied pick fx<=1) {succ_any[r]}/17")
