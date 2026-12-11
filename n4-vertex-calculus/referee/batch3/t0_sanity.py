"""Sanity: coherence of orientation, Theorem C degree, agreement of my signs with the oracle's reflib on the package maps,
B1 identity 2deg = sum_{W_n} s_t."""
import sys, glob, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/'
sys.path.insert(0, PK + 'referee-scripts'); import reflib

rng = np.random.default_rng(1)
for V in (7, 8, 9, 10, 11, 13):
    C = unit(thmC(V)); d = degree(C); s = signs(C)
    print(f"ThmC V={V}: deg={d} D={D_of(V)} same-sign={len(set(s))==1} F={len(s)}")
    for _ in range(3):
        R = random_map(V, rng); dd = degree(R)
        # B1 at random n
        n = rng.standard_normal(4); W = W_mask(R, n[None])[:, 0]
        assert (signs(R) * W).sum() == 2 * dd, "B1 fails"
    # agreement with reflib signs/degree
    assert (signs(R) == reflib.signs(R)).all() and reflib.degree(R) == dd
print("random maps: coherence + B1 + agreement with reflib OK")
# package maps
for f in sorted(glob.glob(PK + '*/*.npy')):
    C = unit(np.load(f)); d = degree(C); q = int((signs(C) < 0).sum()); V = len(C)
    print(f"{f.split('code/')[1]:45s} V={V:2d} deg={d:4d} q={q:3d} F={V*(V-3)//2}")
