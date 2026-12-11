"""Item 4(a): own exhaustive enumeration of all simplicial 3-spheres with n <= 8 vertices (independent of the package's flip walk).

Method: backtracking.  WLOG facet {0,1,2,3} is present.  Maintain the multiset of triangles; repeatedly take the lexicographically
smallest 'open' triangle (in exactly one facet) and close it with every admissible 4th vertex w in {0..n-1} (facet new, no triangle
count exceeding 2, total facets <= f_max(n) = C(n,2) - n, which is f_3 = f_1 - f_0 for a 3-manifold).  When no triangle is open the
complex is a closed strongly connected 3-pseudomanifold; keep it if it uses all n vertices, every edge link is a single cycle and every
vertex link is a 2-sphere (connected closed surface with Euler characteristic 2).  Each labelled complex containing {0,1,2,3} is
reached exactly once (the choice sequence is determined by the complex).  Isomorphism classes by orbit under S_n.
Then every class is certified a PL 3-sphere by a bistellar-flip reduction to the boundary of the 4-simplex (own DFS)."""
import sys, itertools, json, time, collections, numpy as np

def fmax(n): return n * (n - 1) // 2 - n

def enumerate_labelled(n):
    V = range(n); results = []
    first = (0, 1, 2, 3)
    facets = {first}
    tri = collections.Counter(itertools.combinations(first, 3))
    FM = fmax(n)
    def rec():
        opens = [t for t, c in tri.items() if c == 1]
        if not opens:
            results.append(frozenset(facets)); return
        if len(facets) >= FM: return
        t = min(opens)
        for w in V:
            if w in t: continue
            F = tuple(sorted(t + (w,)))
            if F in facets: continue
            new_tris = [tuple(sorted((t[a], t[b], w))) for a, b in ((0, 1), (0, 2), (1, 2))]
            if any(tri[s] >= 2 for s in new_tris): continue
            # the open triangle count must still be closable: fine; add
            facets.add(F); tri[t] += 1
            for s in new_tris: tri[s] += 1
            rec()
            facets.remove(F); tri[t] -= 1
            for s in new_tris:
                tri[s] -= 1
                if tri[s] == 0: del tri[s]
    rec()
    return results

def vertex_set(fac): return sorted(set(v for F in fac for v in F))

def edge_links_are_cycles(fac):
    """every edge: the facets containing it form a single cycle (consecutive share a triangle)."""
    edges = collections.defaultdict(list)
    for F in fac:
        for e in itertools.combinations(F, 2): edges[e].append(F)
    for e, around in edges.items():
        if len(around) < 3: return False
        # link of e = graph on the 'other' vertices with an edge per facet; must be one cycle
        g = collections.defaultdict(set)
        for F in around:
            a, b = [x for x in F if x not in e]; g[a].add(b); g[b].add(a)
        if any(len(s) != 2 for s in g.values()): return False
        start = next(iter(g)); seen = {start}; stack = [start]
        while stack:
            u = stack.pop()
            for w in g[u]:
                if w not in seen: seen.add(w); stack.append(w)
        if len(seen) != len(g): return False
    return True

def vertex_links_are_spheres(fac):
    for v in vertex_set(fac):
        lk = [tuple(x for x in F if x != v) for F in fac if v in F]
        Vl = set(x for T in lk for x in T); El = set(e for T in lk for e in itertools.combinations(T, 2))
        chi = len(Vl) - len(El) + len(lk)
        if chi != 2: return False
        # connected
        adj = collections.defaultdict(set)
        for T in lk:
            for a, b in itertools.combinations(T, 2): adj[a].add(b); adj[b].add(a)
        start = next(iter(Vl)); seen = {start}; stack = [start]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); stack.append(w)
        if seen != Vl: return False
    return True

def orbit_keys(fac, n):
    """all relabellings of the complex as sorted tuples of facet bitmasks (numpy over all n! permutations)."""
    A = np.array(sorted(fac)); P = np.array(list(itertools.permutations(range(n))))
    M = (1 << P[:, A]).sum(axis=2); M.sort(axis=1)
    return set(map(tuple, M))

def canon(fac, n):
    return min(orbit_keys(fac, n))

def classes(labelled, n):
    seen = set(); reps = []
    for fac in labelled:
        key = tuple(sorted((1 << np.array(F)).sum() for F in fac))
        if key in seen: continue
        orb = orbit_keys(fac, n); seen |= orb; reps.append((fac, len(orb)))
    return reps

# ---------------------------------------------------------------- bistellar moves (own) for the PL-sphere certificate
def moves(fac):
    """all bistellar moves applicable to the closed pseudomanifold fac (set of sorted 4-tuples) that keep <= 9 vertices:
    returns list of new facet sets."""
    fac = set(fac); out = []; verts = vertex_set(fac)
    tri = collections.defaultdict(list); edge = collections.defaultdict(list); vert = collections.defaultdict(list)
    for F in fac:
        for t in itertools.combinations(F, 3): tri[t].append(F)
        for e in itertools.combinations(F, 2): edge[e].append(F)
        for v in F: vert[v].append(F)
    # 4-1: vertex of degree 4 whose link is the boundary of a tetrahedron T not already a facet
    for v, around in vert.items():
        if len(around) == 4:
            T = tuple(sorted(set(x for F in around for x in F) - {v}))
            if len(T) == 4 and T not in fac:
                out.append((fac - set(around)) | {T})
    # 3-2: edge of degree 3 with link triangle T not a face... (T must not be a triangle of the complex)
    for e, around in edge.items():
        if len(around) == 3:
            T = tuple(sorted(set(x for F in around for x in F) - set(e)))
            if len(T) == 3 and T not in tri:
                out.append((fac - set(around)) | {tuple(sorted(T + (e[0],))), tuple(sorted(T + (e[1],)))})
    # 2-3: triangle in two facets whose opposite vertices d, e do not form an edge
    for t, around in tri.items():
        if len(around) == 2:
            d = [x for x in around[0] if x not in t][0]; e2 = [x for x in around[1] if x not in t][0]
            if tuple(sorted((d, e2))) not in edge:
                out.append((fac - set(around)) | {tuple(sorted(set(t) - {a} | {d, e2})) for a in t})
    # 1-4: subdivide a facet with a new vertex (only if < 9 vertices)
    if len(verts) < 9:
        w = max(verts) + 1
        for F in fac:
            out.append((fac - {F}) | {tuple(sorted(set(F) - {a} | {w})) for a in F})
    return out

def normalise(fac):
    vs = vertex_set(fac); ren = {v: i for i, v in enumerate(vs)}
    return frozenset(tuple(sorted(ren[x] for x in F)) for F in fac)

def reduce_to_simplex(fac, max_states=200000):
    """DFS/best-first over labelled complexes (<= 9 vertices) preferring fewer facets; success when 5 facets on 5 vertices."""
    import heapq
    start = normalise(fac); seen = {start}; heap = [(len(start), 0, start)]; cnt = 0; parent = {start: None}
    while heap and cnt < max_states:
        f, _, cur = heapq.heappop(heap); cnt += 1
        if f == 5 and len(vertex_set(cur)) == 5:
            # path length
            L = 0; x = cur
            while parent[x] is not None: x = parent[x]; L += 1
            return True, L, cnt
        for nxt in moves(cur):
            nn = normalise(nxt)
            if nn in seen: continue
            seen.add(nn); parent[nn] = cur; heapq.heappush(heap, (len(nn), cnt, nn))
    return False, None, cnt

if __name__ == '__main__':
    out = []; t0 = time.time()
    for n in range(5, 9):
        lab = enumerate_labelled(n)
        good = [fac for fac in lab if len(vertex_set(fac)) == n and edge_links_are_cycles(fac) and vertex_links_are_spheres(fac)]
        reps = classes(good, n)
        fvec = collections.Counter(len(fac) for fac, _ in reps)
        print(f'n={n}: closed pseudomanifolds containing 0123: {len(lab)}; with all {n} vertices, edge links cycles, vertex links 2-spheres: {len(good)}; '
              f'isomorphism classes: {len(reps)}; facet counts {dict(sorted(fvec.items()))}; orbit sizes {sorted(o for _, o in reps)}; {time.time() - t0:.0f}s', flush=True)
        # pseudomanifolds that are not manifolds (for the record)
        nonman = [fac for fac in lab if len(vertex_set(fac)) == n and not (edge_links_are_cycles(fac) and vertex_links_are_spheres(fac))]
        if nonman: print(f'   closed pseudomanifolds on {n} vertices that are NOT manifolds (labelled, containing 0123): {len(nonman)}')
        for fac, orb in reps:
            ok, L, cnt = reduce_to_simplex(fac)
            out.append(dict(n=n, facets=[list(F) for F in sorted(fac)], orbit=orb, aut=int(np.math.factorial(n) // orb) if hasattr(np, 'math') else None,
                            pl_sphere=ok, flips_to_simplex=L))
            if not ok: print('   !! could not reduce to the simplex boundary:', sorted(fac))
    import math
    for rec in out: rec['aut'] = math.factorial(rec['n']) // rec['orbit']
    print('PL-sphere certificates (reduced to boundary of the 4-simplex by bistellar flips):', sum(r['pl_sphere'] for r in out), '/', len(out))
    print('by n: ', {n: sum(1 for r in out if r['n'] == n) for n in range(5, 9)})
    json.dump(out, open('/home/claude/ref5/out/spheres_own.json', 'w'))
    # compare with the package's spheres.json by canonical form
    pk = json.load(open('/home/claude/pkg/batch5-review-2026-12-10/code/p354/spheres.json'))
    pk_canon = {}
    for n, c, fac in pk:
        fac = [tuple(F) for F in fac]; pk_canon.setdefault(canon(fac, n), []).append(len(fac))
    own_canon = {canon([tuple(F) for F in r['facets']], r['n']): r for r in out}
    print('package spheres:', len(pk), '; own classes:', len(own_canon), '; canonical forms equal as sets:', set(pk_canon) == set(own_canon),
          '; package duplicates:', sum(1 for v in pk_canon.values() if len(v) > 1))
    # which package index is C(8,4) (neighbourly: 20 facets, all 28 edges) and which are the 8-vertex neighbourly spheres
    for idx, (n, c, fac) in enumerate(pk):
        if n == 8 and len(fac) == 20: print('   package sphere', idx, 'has 20 facets (neighbourly)')
