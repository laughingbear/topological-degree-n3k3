# Fold lemma (Lemma 20.1) bound: alpha of the dual graph of the 3-ball K - st(v), minimised over v.
#  (a) cyclic polytopes C(V,4), V = 7..13: alpha(D_v) (the same at every vertex by symmetry; computed at v = 0);
#  (b) the 3,540 neighbourly 10-vertex 3-spheres (../n4-neighbourly/data/neighbourly_10.json): distribution of min_v alpha.
# Exact maximum independent sets via networkx max_weight_clique on the complement.
# Usage: python3 code/fold_alpha.py [path to neighbourly_10.json]   (about a minute; needs networkx)
import itertools, json, os, sys
from collections import Counter
import networkx as nx

def alpha_ball(F, v):
    G = [tuple(f) for f in F if v not in f]
    H = nx.Graph(); H.add_nodes_from(range(len(G)))
    for a, b in itertools.combinations(range(len(G)), 2):
        if len(set(G[a]) & set(G[b])) == 3: H.add_edge(a, b)       # dual graph: facets sharing a triangle
    _, w = nx.max_weight_clique(nx.complement(H), weight=None)
    return w

def cyclic(V):
    return [tuple(sorted({i, (i + 1) % V, j, (j + 1) % V})) for i in range(V) for j in range(V)
            if len({i, (i + 1) % V, j, (j + 1) % V}) == 4 and i < j]

print('(a) cyclic polytopes: alpha of the dual graph of C(V,4) - st(0)')
for V in range(7, 14):
    F = sorted(set(cyclic(V))); assert len(F) == V * (V - 3) // 2
    print(f'  V={V}: facets {len(F)}, alpha(D_0) = {alpha_ball(F, 0)}, floor(V(V-3)/8) = {V * (V - 3) // 8}')

path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-neighbourly', 'data', 'neighbourly_10.json')
L = json.load(open(path))
m = [min(alpha_ball(F, v) for v in range(10)) for F in L]
print(f'(b) neighbourly 10-vertex 3-spheres: {len(L)}; distribution of min_v alpha: {sorted(Counter(m).items())}')
print(f'    spheres where Lemma 20.1 alone gives |deg| <= 8 = floor(10*7/8): {sum(1 for x in m if x <= 8)}')
