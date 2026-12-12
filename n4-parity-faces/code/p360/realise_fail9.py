"""Realise the V = 9 packing failures by real paths: Gale dual of the moment-curve C(8,4), relabelled onto each failing labelled complex.
Report U, nu, U - 2 nu, Phi_face, Phi_LP (P357 exact), and that the Gale complex of the path equals the target complex."""
import sys, os, json, itertools, numpy as np, networkx as nx
from networkx.algorithms import isomorphism
from scipy.linalg import null_space
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
exec(open(os.path.join(H_, 'packing.py')).read().split("tab = collections.Counter()")[0].replace("N = int(sys.argv[1]); label = sys.argv[2]", "N = 8; label = 'x'"))
from mutlib import phi_lp
from fliplib import bits
cert = json.load(open(os.path.join(H_, '..', 'p358', 'out', 'certificates_V9_U10.json')))
allc = {frozenset(c['facets']) for c in cert}
fails = [c for c in allc if (lambda A: A['U'] > 9 and A['U'] - 2 * nu_of(A)[0] > 8)(S.analyse(set(c)))]
t = np.arange(1, N + 1, dtype=float); Mo = np.vstack([t ** e for e in range(5)])       # 5 x 8, homogenised moment curve in R^4
Gd = null_space(Mo)                                                                 # 8 x 3: Gale dual vectors (the path)
def gale_fac(g):
    fac = set()
    for Q in itertools.combinations(range(N), 4):
        a, b, c, d = (g[x] for x in Q)
        dep = np.sign([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
        if (dep == dep[0]).all(): fac.add(S.ALL ^ sum(1 << x for x in Q))
    return frozenset(fac)
base = gale_fac(Gd)
def graph(fac):
    G = nx.Graph()
    for F in fac:
        for v in bits(F): G.add_edge(('F', F), ('v', v))
    nx.set_node_attributes(G, {n: n[0] for n in G}, 't'); return G
print('Gale complex of the moment-curve dual is C(8,4) (standard):', base == frozenset(S.cyclic()))
for tgt in fails:
    A = S.analyse(set(tgt)); GM = isomorphism.GraphMatcher(graph(base), graph(tgt), node_match=lambda x, y: x['t'] == y['t'])
    m = next(GM.isomorphisms_iter(), None)
    if m is None:
        print('target U', A['U'], 'nu', nu_of(A)[0], 'Phi_face', S.phi_face(A), 'facets', len(tgt), '| not a labelling of C(8,4); vertices', bin(__import__('functools').reduce(lambda x, y: x | y, tgt)).count('1')); continue
    p = [m[('v', i)][1] for i in range(N)]
    g = np.zeros_like(Gd)
    for i in range(N): g[p[i]] = Gd[i]
    ok = gale_fac(g) == tgt; nu = nu_of(A)[0]
    print('target U', A['U'], 'nu', nu, 'U-2nu', A['U'] - 2 * nu, 'Phi_face', S.phi_face(A), '| real path realises it:', ok, '| Phi_LP of that path', phi_lp(g),
          '| labelling p', p)
