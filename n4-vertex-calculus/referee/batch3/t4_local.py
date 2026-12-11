"""N2 (V11 counterexample: no N'=0 cell at any vertex, margins), E4 (V19 witness, exact), P342 table (min N' near C_v vs fx),
E6 survey columns (vertices / edge midpoints) on the 18 package maps."""
import sys, time, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *; from mylocal import *
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/'
MAPS = ['p339/flat_V9_random_s1_or', 'p339/flat_V11_random_s3_or', 'p339/flat_V13_random_s5_or', 'p339/flat_V15_anneal_s24_or',
        'p339/flat_V17_resume_s42_or', 'p339/flat_V19_resume_s61_or', 'p337/v3_V13_s31_dmin14', 'p337/v2_V13_s12_thmc',
        'p343/V11_nearext_p339_or', 'p344/V11_s601', 'p344/V11_s602', 'p344/V11_s603_fromCE', 'p344/V13_s604', 'p344/V13_s605',
        'p344/V15_s606', 'p344/V15_s607', 'p344/V17_s608', 'p341/adv_V19_s504']

def margins(C):
    """degeneracy margins of the vertex cone tests: min |lam| over all (facet t, vertex v not in t) and min |det|."""
    V = len(C); FA = facet_array(V); L = lam_all(C, C)          # (F, V, 4): coefficients of C_v in facet t
    notin = ~np.array([[v in t for v in range(V)] for t in FA])  # (F,V)
    lam_min = np.abs(L[notin]).min()
    det_min = np.abs(np.linalg.det(gens(C))).min()
    return lam_min, det_min

print("== N2: V = 11 counterexample")
C = orient(np.load(PK + 'p343/V11_nearext_p339_or.npy')); V = len(C); tris, Nrm = triangle_normals(C)
fx = [vertex_stats(C, v)['fx'] for v in range(V)]
near = [local_min(C, C[v], Nrm) for v in range(V)]
print(f"  fx = {fx}; min N' near C_v (own prober) = {near}; min over vertices = {min(near)}")
print(f"  margins: min |lambda| in vertex cone tests = {margins(C)[0]:.2e}, min |det| = {margins(C)[1]:.2e}")
# perturbation stability of fx
rng = np.random.default_rng(3); stab = all([vertex_stats(unit(C + 1e-8 * rng.standard_normal(C.shape)), v)['fx'] for v in range(V)] == fx for _ in range(5))
print(f"  fx unchanged under 5 random 1e-8 perturbations: {stab}")

print("== E4: V = 19 attacked map, min N' near C_v and an exact witness")
C = orient(np.load(PK + 'p341/adv_V19_s504.npy')); V = len(C); tris, Nrm = triangle_normals(C); t0 = time.time()
near = []; wit = {}
for v in range(V):
    m, n, ncirc, nprobe = local_min(C, C[v], Nrm, return_dirs=True); near.append(m)
    if m == 0: wit[v] = n
print(f"  min N' near C_v = {near}  (zeros at {[v for v in range(V) if near[v]==0]})  [{time.time()-t0:.0f}s]")
for v in list(wit)[:2]:
    n = wit[v]; Np, nW, nP, nQ, mg = exact_Nprime(C, n)
    print(f"  exact rational check of witness near C_{v}: N' = {Np}, |W| = {nW}, |W cap P| = {nP}, |W cap Q| = {nQ} (2deg = {nP-nQ}),"
          f" smallest |Cramer coefficient| = {mg:.2e}; direction = {np.array2string(n, precision=12)}")
    np.save(f'/home/claude/ref/witness_V19_C{v}.npy', n)

print("== P342 table: min N' near C_v vs fx(v) on the eight maps")
tot = eq = plus1 = 0
for name in MAPS[:8]:
    C = orient(np.load(PK + name + '.npy')); V = len(C); tris, Nrm = triangle_normals(C)
    fx = [vertex_stats(C, v)['fx'] for v in range(V)]; near = [local_min(C, C[v], Nrm) for v in range(V)]
    diff = [near[v] - fx[v] for v in range(V)]
    tot += V; eq += sum(d == 0 for d in diff); plus1 += sum(d == 1 for d in diff)
    print(f"  {name:30s} vertices with adjacent N'=0: {[v for v in range(V) if near[v]==0]}; fx=0 at {[v for v in range(V) if fx[v]==0]};"
          f" near-fx = {diff}")
print(f"  totals: {tot} vertices, near == fx at {eq}, == fx+1 at {plus1}, other {tot-eq-plus1}")

print("== E6 survey: min N' over cells adjacent to vertices / edge midpoints, 18 maps")
for name in MAPS:
    C = orient(np.load(PK + name + '.npy')); V = len(C); tris, Nrm = triangle_normals(C); t0 = time.time()
    nv = min(local_min(C, C[v], Nrm) for v in range(V))
    ne = min(local_min(C, C[v] + C[(v + 1) % V], Nrm) for v in range(V))
    print(f"  {name:30s} vertices: {nv}   edge midpoints: {ne}   [{time.time()-t0:.0f}s]")
