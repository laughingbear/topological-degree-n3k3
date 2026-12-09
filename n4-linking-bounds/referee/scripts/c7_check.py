
# c7_check.py -- recompute the sink patterns of every configuration in p316_realised_configs.json with the referee's sink test
import sys, json, itertools, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
PKG = sys.argv[1] if len(sys.argv) > 1 else '/home/claude/pkg/linking-review-2026-12-09'
d = json.load(open(PKG + '/code/p316_realised_configs.json')); glob = 1e9
for key, rec in d.items():
    U = np.array(rec['vectors'], float); P, C = U[:8], U[8:]; pats = []
    for t in range(len(C) - 1):
        s = [int(sink(P[0], P[i], P[i + 1], C[t], C[t + 1])) for i in range(1, 7)]; pats.append(''.join('+' if x > 0 else '-' if x < 0 else '.' for x in s))
    mine = '|'.join(pats); tot = sum(p.count('+') - p.count('-') for p in pats)
    Un = U / np.linalg.norm(U, axis=1, keepdims=True); dets = np.array([abs(np.linalg.det(Un[list(S)])) for S in itertools.combinations(range(len(U)), 4)])
    cell = []                              # the determinants that actually decide the pattern
    for t in range(len(C) - 1):
        for i in range(1, 7):
            G = [i, i + 1, 8 + t, 9 + t]; cell += [abs(np.linalg.det(Un[G]))] + [abs(np.linalg.det(Un[G[:a] + [0] + G[a + 1:]])) for a in range(4)]
    # robustness: does the pattern survive random relative perturbations of size delta?
    rng = np.random.default_rng(0); surv = {}
    for delta in (1e-6, 1e-5, 1e-4, 1e-3):
        okc = 0
        for trial in range(200):
            V = Un + delta * rng.standard_normal(Un.shape); Pv, Cv = V[:8], V[8:]
            okc += all(''.join('+' if x > 0 else '-' if x < 0 else '.' for x in [int(sink(Pv[0], Pv[i], Pv[i + 1], Cv[t], Cv[t + 1])) for i in range(1, 7)]) == pats[t] for t in range(len(Cv) - 1))
        surv[delta] = okc / 200
    stored = rec.get('patterns'); glob = min(glob, dets.min())
    print(f'{key}\n   vectors {len(U)} (norms {np.linalg.norm(U, axis=1).min():.4f}..{np.linalg.norm(U, axis=1).max():.4f}); my patterns {mine}; total {tot} (stored total {rec.get("total")}); stored patterns string equal: {stored == mine if stored is not None else None} ({stored})'
          f'\n   min |det| over all {len(dets)} 4-subsets (unit vectors) {dets.min():.3e} (stored {rec.get("min_abs_det")}); min over the pattern-deciding determinants {min(cell):.3e}; pattern survival under noise {surv}')
print('smallest |det| over all 4-subsets of all configurations:', f'{glob:.3e}')
