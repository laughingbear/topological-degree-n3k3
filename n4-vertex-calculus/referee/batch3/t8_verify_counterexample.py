"""Verify the candidate (V1', c=1) counterexample(s): fx >= 2 at every vertex, near-extremal degree."""
import sys, glob, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *; from mylocal import *
for f in sys.argv[1:]:
    C = orient(np.load(f)); V = len(C); k = (V - 3) // 2; s = signs(C); d = degree(C, trials=12); q = int((s < 0).sum())
    st = [vertex_stats(C, v) for v in range(V)]; fx = [x['fx'] for x in st]
    tris, Nrm = triangle_normals(C)
    near = [local_min(C, C[v], Nrm, nrand=2000, seed=7) for v in range(V)]
    nearE = [local_min(C, C[v] + C[(v + 1) % V], Nrm, nrand=500) for v in range(V)]
    # margins of the fixed-part cone tests and determinants
    FA = facet_array(V); L = lam_all(C, C); notin = ~np.array([[v in t for v in range(V)] for t in FA])
    lam_min = np.abs(L[notin]).min(); det_min = np.abs(np.linalg.det(gens(C))).min()
    # relative margin of the triangle hyperplanes vs vertices (genericity of the arrangement near vertices)
    rng = np.random.default_rng(0)
    stab = all([vertex_stats(unit(C + 1e-7 * rng.standard_normal(C.shape)), v)['fx'] for v in range(V)] == fx for _ in range(10))
    rng2 = np.random.default_rng(5); w = [link_degree(C, v, rng=rng2) for v in range(V)]
    print(f"== {f}")
    print(f"  V={V} k={k} deg={d} (D={D_of(V)}, D-(k-1)={D_of(V)-(k-1)}) q={q} slack={V*k-4*d}")
    print(f"  fx = {fx}  min_v fx = {min(fx)}")
    print(f"  min N' over cells adjacent to C_v (own prober, sector midpoints + 2000 random) = {near}  min = {min(near)}")
    print(f"  min N' adjacent to edge midpoints = {nearE}  min = {min(nearE)}")
    print(f"  margins: min |lambda| (vertex cone tests) = {lam_min:.2e}, min |det| = {det_min:.2e}; fx stable under 10 x 1e-7 perturbations: {stab}")
    print(f"  w_v = {w}; identity fixP-fixQ+w_v=2deg at all v: {all(x['fixP']-x['fixQ']+ww==2*d for x,ww in zip(st,w))}; fixQ = {[x['fixQ'] for x in st]}")
    np.save(f.replace('.npy', '_or.npy'), C)
