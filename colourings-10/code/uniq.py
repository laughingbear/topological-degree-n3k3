# uniq.py -- 2026-12-05 (v2 of the note; uniqueness question raised by Q. Wang). For each named sphere: brute force over ALL 5^10 colourings (brute.py's degree
# convention, target facet {0,1,2,3}), select |deg| = D (all maps / non-degenerate maps), and count orbits under Aut(K) x S5
# (Aut(K) = all vertex permutations preserving the facet set, orientation-reversing ones included; S5 = relabelling target colours).
# Usage: python3 -I code/uniq.py data/examples.json > logs/uniq.log   (needs numpy and pynauty; about 1 minute)
import json, sys, itertools, numpy as np, pynauty
EX = {e['name']: e for e in json.load(open(sys.argv[1]))}
def orient(F):
    tri = {}
    for f in F:
        for i in range(4): tri.setdefault(f[:i] + f[i+1:], []).append((f, i))
    eps = {F[0]: 1}; st = [F[0]]
    while st:
        f = st.pop()
        for i in range(4):
            for g, j in tri[f[:i] + f[i+1:]]:
                if g != f and g not in eps: eps[g] = -eps[f] * (-1) ** (i + j); st.append(g)
    assert len(eps) == len(F); return eps
sgn = np.zeros(625, dtype=np.int8)
for p in itertools.permutations(range(4)):
    s = 1
    for a in range(4):
        for b in range(a + 1, 4):
            if p[a] > p[b]: s = -s
    sgn[p[0] * 125 + p[1] * 25 + p[2] * 5 + p[3]] = s
allc = np.array(list(itertools.product(range(5), repeat=10)), dtype=np.int8)
def aut(F, V):
    n = V + len(F); g = pynauty.Graph(n, adjacency_dict={V + i: list(f) for i, f in enumerate(F)},
                                      vertex_coloring=[set(range(V)), set(range(V, n))])
    gens = [tuple(p[:V]) for p in pynauty.autgrp(g)[0]]
    G = {tuple(range(V))}; fr = list(G)
    while fr:
        nf = []
        for a in fr:
            for s in gens:
                c = tuple(s[a[i]] for i in range(V))
                if c not in G: G.add(c); nf.append(c)
        fr = nf
    FS = set(F)
    for p in G: assert {tuple(sorted(p[v] for v in f)) for f in F} == FS
    return sorted(G)
def norm(c):
    m = {}; return tuple(m.setdefault(x, len(m)) for x in c)
def run(name, D):
    e = EX[name]; F = [tuple(sorted(f)) for f in e['facets']]; V = e['V']; eps = orient(F)
    deg = np.zeros(len(allc), dtype=np.int16); nd = np.ones(len(allc), dtype=bool)
    for f in F:
        a, b, c, d = (allc[:, x].astype(np.int16) for x in f)
        deg += eps[f] * sgn[a * 125 + b * 25 + c * 5 + d]
        nd &= (a != b) & (a != c) & (a != d) & (b != c) & (b != d) & (c != d)
    G = aut(F, V)
    out = {'sphere': name, 'facets': len(F), 'D': D, 'maxabs': int(np.abs(deg).max()), '|Aut|': len(G)}
    for lab, sel in (('all', np.abs(deg) == D), ('nondeg', (np.abs(deg) == D) & nd)):
        idx = np.nonzero(sel)[0]; cols = [tuple(int(x) for x in allc[i]) for i in idx]
        orbS5 = {norm(c) for c in cols}
        orbG = {min(norm(tuple(c[p[v]] for v in range(V))) for p in G) for c in cols}
        out[lab] = {'colourings': len(cols), 'S5_orbits': len(orbS5), 'AutxS5_orbits': len(orbG), 'reps': sorted(orbG)[:5]}
    # check the stored example lies in the set
    c0 = tuple(e['colouring']); out['example_in_set'] = norm(c0) in {norm(tuple(int(x) for x in allc[i])) for i in np.nonzero(np.abs(deg) == D)[0]}
    print(json.dumps(out), flush=True)
for name, D in (('census10_128691', 6), ('census10_57765', 5), ('census10_15321', 5), ('census10_75443', 5), ('census10_76249', 5)):
    run(name, D)
