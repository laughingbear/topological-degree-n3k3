#!/usr/bin/env python3
# ref_rung3_witnesses.py -- write-up referee: recompute the sink patterns of witnesses/p316_realised_configs.json from the README's
# definition (section 1), and test the section-6 sentence "the eight base vectors lie close to one great 2-sphere and the columns
# alternate between its two sides": singular values of the 8x4 base matrix, and the signs of the columns' components along the
# smallest right-singular direction.  Also: the stored min |det| and the robustness of each pattern under perturbation.
import sys, json, itertools, numpy as np
W = json.load(open(sys.argv[1])); rng = np.random.default_rng(316)
def sink(P0, Pi, Pi1, J, K):
    G = [Pi, Pi1, J, K]; g = np.sign(np.linalg.det(np.array(G)))
    return int(g) if all(np.sign(np.linalg.det(np.array(G[:a] + [P0] + G[a + 1:]))) == -g for a in range(4)) else 0
def pattern(V, nbase=8):
    cols = V[nbase:]; out = []
    for c in range(1, len(cols)):
        out.append(''.join({1: '+', -1: '-', 0: '.'}[sink(V[0], V[i], V[i + 1], cols[c - 1], cols[c])] for i in range(1, nbase - 1)))
    return out
for key, rec in W.items():
    V = np.array(rec['vectors']); base = V[:8]; cols = V[8:]
    pats = pattern(V); tot = sum(p.count('+') - p.count('-') for p in pats)
    stored = [s.strip() for s in rec['patterns'].split('|')]
    sv = np.linalg.svd(base, compute_uv=False); nu = np.linalg.svd(base)[2][3]           # direction of smallest singular value
    hts = cols @ nu; base_h = base @ nu
    md = min(abs(np.linalg.det(np.array(S))) for S in itertools.combinations(V, 4))
    rob = 0
    for _ in range(200):
        Vp = V + 1e-4 * rng.standard_normal(V.shape) * np.linalg.norm(V, axis=1, keepdims=True)
        rob += pattern(Vp) == stored
    print(f"{key}: own patterns {pats} total {tot} | stored {stored} total {rec['total']} match {pats == stored} | min|det| own {md:.2e} stored {rec.get('min_abs_det')}"
          f"\n   base singular values {np.round(sv, 3)}; |base heights| max {abs(base_h).max():.3f}; column heights along nu {np.round(hts, 3)}"
          f" -> signs {''.join('+' if h > 0 else '-' for h in hts)}; alternate: {all(hts[i] * hts[i+1] < 0 for i in range(len(hts) - 1))}; pattern kept in 200/200 perturbations at 1e-4: {rob}")
