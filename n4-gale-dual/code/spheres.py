"""P354 step 1: all simplicial 3-spheres with <= 8 vertices, by random bistellar flips from the boundary of the 4-simplex
(vertex count capped at 9 during the walk), deduplicated by a canonical form over all relabellings.
Completeness certificate: the known counts 1, 2, 5, 39 for 5, 6, 7, 8 vertices (Barnette; Grunbaum-Sreedharan)."""
import itertools, json, os, sys, time, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
def canon(fac):
    verts = sorted(set(v for F in fac for v in F)); n = len(verts); idx = {v: i for i, v in enumerate(verts)}
    A = np.array([[idx[v] for v in F] for F in fac])                     # (f,4)
    P = np.array(list(itertools.permutations(range(n))))                 # (n!, n)
    M = (1 << P[:, A]).sum(axis=2)                                       # (n!, f) bitmasks of relabelled facets
    M.sort(axis=1)
    best = min(map(tuple, M))                                            # lexicographic min
    return (n, best)
def link_vertex(fac, v): return [tuple(x for x in F if x != v) for F in fac if v in F]
def flip_random(fac, rng, vmax):
    fac = set(fac); verts = sorted(set(v for F in fac for v in F)); kind = rng.integers(4)
    if kind == 0 and len(verts) < vmax:                                  # 1-4: subdivide a facet
        F = list(fac)[rng.integers(len(fac))]; w = max(verts) + 1
        fac.remove(F); fac |= {tuple(sorted(set(F) - {a} | {w})) for a in F}; return fac
    if kind == 1 and len(verts) > 5:                                     # 4-1: remove a degree-4 vertex
        cand = [v for v in verts if sum(v in F for F in fac) == 4]
        if cand:
            v = cand[rng.integers(len(cand))]; lk = link_vertex(fac, v); T = tuple(sorted(set(sum(lk, ()))))
            if len(T) == 4 and T not in fac:
                fac -= {F for F in fac if v in F}; fac.add(T)
                rem = sorted(set(x for F in fac for x in F)); ren = {x: i for i, x in enumerate(rem)}
                return {tuple(sorted(ren[x] for x in F)) for F in fac}
        return None
    if kind == 2:                                                        # 2-3: two facets sharing a triangle, opposite edge new
        F = list(fac)[rng.integers(len(fac))]; tri = tuple(sorted(rng.choice(F, 3, replace=False)))
        other = [G for G in fac if G != F and set(tri) <= set(G)]
        if len(other) != 1: return None
        d = (set(F) - set(tri)).pop(); e = (set(other[0]) - set(tri)).pop()
        if any(d in G and e in G for G in fac): return None
        fac -= {F, other[0]}; fac |= {tuple(sorted(set(tri) - {a} | {d, e})) for a in tri}; return fac
    if kind == 3:                                                        # 3-2: edge of degree 3, link triangle not present
        F = list(fac)[rng.integers(len(fac))]; d, e = rng.choice(F, 2, replace=False)
        around = [G for G in fac if d in G and e in G]
        if len(around) != 3: return None
        tri = tuple(sorted(set(sum([tuple(set(G) - {d, e}) for G in around], ()))))
        if len(tri) != 3 or any(set(tri) <= set(G) for G in fac): return None
        fac -= set(around); fac |= {tuple(sorted(set(tri) | {d})), tuple(sorted(set(tri) | {e}))}; return fac
    return None
if __name__ == '__main__':
    secs = float(sys.argv[1]); seed = int(sys.argv[2]); vmax = 9
    out = os.path.join(HERE, 'spheres.json')
    found = {}
    if os.path.exists(out):
        for n, c, fac in json.load(open(out)): found[(n, tuple(c))] = fac
    rng = np.random.default_rng(seed); fac = {tuple(F) for F in itertools.combinations(range(5), 4)}; t0 = time.time(); steps = 0
    while time.time() - t0 < secs:
        new = flip_random(fac, rng, vmax); steps += 1
        if new is None: continue
        fac = new; n = len(set(v for F in fac for v in F))
        if n <= 8 and rng.random() < 0.3:
            key = canon(sorted(fac))
            if key not in found: found[key] = sorted(fac)
    json.dump([[int(k[0]), [int(x) for x in k[1]], [[int(a) for a in F] for F in v]] for k, v in found.items()], open(out, "w"))
    from collections import Counter
    print('steps', steps, 'counts by #vertices', dict(sorted(Counter(k[0] for k in found).items())), '(target 5:1 6:2 7:5 8:39)')
