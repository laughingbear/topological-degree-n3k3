"""Integrity of the sphere lists: each member a 3-sphere (closed pseudomanifold with 2-sphere links + a shelling that
is re-verified from the definition), pairwise non-isomorphic (two independent canonical forms: nauty and an own
flag-BFS canonical form), counts against Lutz (arXiv:math/0604018, Tables 1 and 2), neighbourly lists = neighbourly
members of the full lists.
usage: D_lists.py small | big"""
import sys, json, random, itertools, time
sys.path.insert(0, '/home/claude/referee')
from lib import *
import pynauty
from collections import Counter, defaultdict, deque

mode = sys.argv[1]


def nauty_cert(F, V):
    adj = {v: [] for v in range(V)}
    for i, G in enumerate(F):
        for x in G:
            adj[x].append(V + i)
    g = pynauty.Graph(V + len(F), adjacency_dict=adj, vertex_coloring=[set(range(V)), set(range(V, V + len(F)))])
    return pynauty.certificate(g)


def own_canon(F, V):
    """own canonical form, independent of nauty: for every start flag (facet + ordering of its 4 vertices), a BFS
    through the ridges labels all vertices in a forced way; the lexicographically smallest relabelled facet list is a
    complete isomorphism invariant (the complex is strongly connected).  Start flags restricted to those with
    lexicographically minimal vertex-valence tuple (an isomorphism-invariant restriction)."""
    val = Counter(x for G in F for x in G)
    rm = ridge_map(F)
    nbr = {}
    for r, ((a, i), (b, j)) in rm.items():
        nbr[(a, F[a][i])] = (b, F[b][j]); nbr[(b, F[b][j])] = (a, F[a][i])
    best_key = min(tuple(sorted(val[x] for x in G)) for G in F)
    best = None
    for s, G in enumerate(F):
        if tuple(sorted(val[x] for x in G)) != best_key:
            continue
        for perm in itertools.permutations(G):
            if tuple(val[x] for x in perm) != best_key:
                continue
            lab = {x: i for i, x in enumerate(perm)}
            dq = deque([(s, perm)]); seen = {s}
            while dq:
                a, order = dq.popleft()        # order: vertices of facet a sorted by label
                for x in order:                # deterministic: cross the ridge opposite x, in label order
                    b, y = nbr[(a, x)]
                    if y not in lab:
                        lab[y] = len(lab)
                    if b not in seen:
                        seen.add(b)
                        dq.append((b, tuple(sorted(F[b], key=lab.get))))
            cand = sorted(tuple(sorted(lab[x] for x in H)) for H in F)
            if best is None or cand < best:
                best = cand
    return tuple(best)


def check_list(name, L, V, own=True, shell=True):
    t0 = time.time()
    res = {'name': name, 'V': V, 'count': len(L)}
    bad = []
    certs = []; owns = []; fv = Counter()
    rng = random.Random(5)
    for i, F in enumerate(L):
        F = norm(F)
        if not is_closed_pm_with_sphere_links(F, V):
            bad.append((i, 'not a closed pseudomanifold with 2-sphere links')); continue
        f = fvector(F); fv[f] += 1
        if f[3] != f[1] - V or f[2] != 2 * f[3]:
            bad.append((i, 'f-vector'))
        if shell:
            sh = find_shelling(F)
            tries = 0
            while sh is None and tries < 20:
                sh = find_shelling(F, start=rng.randrange(len(F)), rng=rng); tries += 1
            if sh is None or not verify_shelling(sh) or sorted(sh) != F:
                bad.append((i, 'no shelling found/verified'))
        certs.append(nauty_cert(F, V))
        if own:
            owns.append(own_canon(F, V))
    res['bad'] = bad
    res['fvectors'] = {str(k): v for k, v in sorted(fv.items())}
    res['distinct_nauty'] = len(set(certs))
    if own:
        res['distinct_own_canon'] = len(set(owns))
        # the two partitions must coincide
        m1 = defaultdict(set)
        for c, o in zip(certs, owns):
            m1[c].add(o)
        res['partitions_agree'] = all(len(s) == 1 for s in m1.values()) and len(set(certs)) == len(set(owns))
    res['time'] = round(time.time() - t0, 1)
    print({k: v for k, v in res.items()}, flush=True)
    return res, certs


out = []
if mode == 'small':
    S = load('data/spheres.json')
    full = {}
    for V in range(5, 10):
        r, c = check_list('spheres.json[%d]' % V, S[str(V)], V); out.append(r); full[V] = (S[str(V)], c)
    for V in range(6, 10):
        L = load('data/neighbourly_%d.json' % V)
        r, c = check_list('neighbourly_%d' % V, L, V); out.append(r)
        r['all_neighbourly'] = all(fvector(norm(F))[1] == V * (V - 1) // 2 for F in L)
        neigh_full = {cc for F, cc in zip(*full[V]) if fvector(norm(F))[1] == V * (V - 1) // 2}
        r['equals_neighbourly_members_of_full_list'] = (set(c) == neigh_full)
        print(' neighbourly:', r['all_neighbourly'], ' = neighbourly members of full list:', r['equals_neighbourly_members_of_full_list'], len(neigh_full))
    L = load('data/neighbourly_10.json')
    r, c = check_list('neighbourly_10', L, 10); out.append(r)
    r['all_neighbourly'] = all(fvector(norm(F))[1] == 45 for F in L)
    json.dump(c and [x.hex() for x in c], open('/home/claude/referee/tmp_neigh10_certs.json', 'w'))
    print(' neighbourly:', r['all_neighbourly'])
else:
    S10 = load('data/spheres10.json.gz')
    r, c = check_list('spheres10 (all 247,882)', S10, 10, own=False, shell=True); out.append(r)
    lutz = {30: 30, 31: 124, 32: 385, 33: 952, 34: 2142, 35: 4340, 36: 8106, 37: 13853, 38: 21702, 39: 30526, 40: 38553,
            41: 42498, 42: 39299, 43: 28087, 44: 13745, 45: 3540}
    mine = Counter(fvector(norm(F))[1] for F in S10)
    r['by_edges'] = dict(sorted(mine.items()))
    r['matches_Lutz_Table2_S3_column'] = (dict(mine) == lutz)
    print('by edges', r['by_edges'], 'matches Lutz Table 2:', r['matches_Lutz_Table2_S3_column'])
    n10 = set(bytes.fromhex(x) for x in json.load(open('/home/claude/referee/tmp_neigh10_certs.json')))
    neigh_full = {cc for F, cc in zip(S10, c) if len(F) == 35}
    r['neighbourly_10_equals_neighbourly_members'] = (n10 == neigh_full)
    print('neighbourly_10 == E=45 members of spheres10 up to isomorphism:', n10 == neigh_full, len(neigh_full))
    # the special indices
    r['sphere_deg9_is_index_101272'] = norm(load('data/sphere_deg9.json')['facets']) == norm(S10[101272])
    r['sat8_edge_numbers'] = sorted(Counter(fvector(norm(S10[i]))[1] for i in load('data/sat8_idx.json')).items())
    print('sphere_deg9 == spheres10[101272]:', r['sphere_deg9_is_index_101272'], ' sat8 edge numbers:', r['sat8_edge_numbers'])
json.dump(out, open('/home/claude/referee/out_D_lists_%s.json' % mode, 'w'), indent=1, default=str)
