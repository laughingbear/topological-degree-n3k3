"""Item 4(d): the S4 chain on actual paths (own code): for random V = 9 paths with a crossing and for all stored V = 9 vertices,
(i) the facet complex of the Gale polytope P is one of the 47 spheres (canonical form) -- i.e. a simplicial 3-sphere on 5..8 vertices;
(ii) the geometric iota equals (one global sign per path) x the coherent-orientation sign of the sorted facet (what f9_own uses);
(iii) Phi_LP <= Phi_face, with Phi_face computed combinatorially from the labelled sphere equal to Phi_face computed from the normals;
(iv) the number of vertices of P takes every value 5..8 and never < 5."""
import sys, json, collections, itertools, numpy as np
sys.path.insert(0, '/home/claude/ref5'); from ref5lib import *
from spheres_own import canon
from f9_own import coherent_signs, feasible, weights, HTAB
exec(open('/home/claude/ref5/check_N1N2.py').read().split('maps9 = ')[0])     # load_maps() only
own = json.load(open('/home/claude/ref5/out/spheres_own.json'))
canon_set = {canon([tuple(F) for F in r['facets']], r['n']) for r in own}
N = 8

def comb_phi_face(fac_labelled):
    """fac_labelled: facets as sorted label tuples (labels = the Gale indices 0..7 actually present)."""
    verts = sorted(set(v for F in fac_labelled for v in F)); ren = {v: i for i, v in enumerate(verts)}
    fac = sorted(tuple(ren[v] for v in F) for F in fac_labelled)
    o = coherent_signs(fac); P, ne = feasible(fac)
    W, U = weights(fac, o, np.array([verts]))             # labelling: sphere vertex i -> label verts[i]
    val = int(np.abs(P.astype(np.int64) @ W[0].astype(np.int64)).max())
    return val, {tuple(verts[v] for v in F): int(w) for F, w in zip(fac, W[0])}, int(U[0])

def check(g):
    r = analyse(g)
    if not r['cross']: return None
    facs = sorted(r['fac'].keys()); nv = len(r['vertices_P'])
    verts = sorted(set(v for F in facs for v in F)); ren = {v: i for i, v in enumerate(verts)}
    is_sphere = canon(sorted(tuple(ren[v] for v in F) for F in facs), len(verts)) in canon_set
    pf_c, Wd, U_c = comb_phi_face(facs)
    prods = {Wd[F_of(*p, N)] * r['iota'][p] for p in r['cross']}
    pf_g = phi_face(r)[0]; pl = phi_lp(r)[0]
    return dict(nv=nv, is_sphere=is_sphere, one_sign=(len(prods) == 1), U=len(r['cross']), U_c=U_c, pl=pl, pf_g=pf_g, pf_c=pf_c)

rng = np.random.default_rng(2026); stats = collections.Counter(); nvh = collections.Counter(); n = 0; worst = []
while n < 400:
    g = rand_path(N, rng, 'walk' if n % 2 else 'uniform', step=0.7)
    if min_minor(g) < 1e-7: continue
    res = check(g)
    if res is None: continue
    n += 1; nvh[res['nv']] += 1
    stats['sphere'] += res['is_sphere']; stats['one_sign'] += res['one_sign']; stats['U_match'] += (res['U'] == res['U_c'])
    stats['face_equal'] += (res['pf_g'] == res['pf_c']); stats['LP<=face'] += (res['pl'] <= res['pf_c'])
    if not (res['is_sphere'] and res['one_sign'] and res['pf_g'] == res['pf_c'] and res['pl'] <= res['pf_c']): worst.append(res)
print(f'random V=9 paths with a crossing: {n}; P is one of the 47 spheres: {stats["sphere"]}; iota = global sign x orientation: {stats["one_sign"]}; '
      f'U match: {stats["U_match"]}; Phi_face geometric = combinatorial: {stats["face_equal"]}; Phi_LP <= Phi_face: {stats["LP<=face"]}')
print('  #vertices of P:', dict(sorted(nvh.items())), '; failures:', worst)
stats = collections.Counter(); n = 0; worst = []
for name, C in load_maps():
    if len(C) != 9: continue
    for v in range(9):
        g, h = planar_data(C, v); res = check(g)
        if res is None: continue
        n += 1
        stats['sphere'] += res['is_sphere']; stats['one_sign'] += res['one_sign']; stats['face_equal'] += (res['pf_g'] == res['pf_c']); stats['LP<=face'] += (res['pl'] <= res['pf_c'])
        if not (res['is_sphere'] and res['one_sign'] and res['pf_g'] == res['pf_c'] and res['pl'] <= res['pf_c']): worst.append((name, v, res))
print(f'stored V=9 vertices with a crossing: {n}; sphere: {stats["sphere"]}; one sign: {stats["one_sign"]}; Phi_face geo = comb: {stats["face_equal"]}; Phi_LP <= Phi_face: {stats["LP<=face"]}; failures: {worst}')
