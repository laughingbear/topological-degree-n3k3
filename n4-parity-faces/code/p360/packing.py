"""P360 packing test.  A usable relation = 4 H-facets (crossing pairs) on the facet cycle of one F* face (window or end block), in cyclic order,
with iota alternating along that order (so sum_H iota*eta over them is <= 2 instead of 4).  nu = max number of pairwise H-disjoint usable
relations (exact ILP).  Then Phi_face <= U - 2 nu.  Packing statement: U - 2 nu <= k^2 (and <= k^2 - 1 when U > k^2).
Usage: packing.py N label file.json [...]   (files: P360 certificate files, or P358 V=9 certificate file with N = 8)"""
import sys, os, json, itertools, collections, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p359'))
import famlib
from famlib import Setting, tri_cycles, FAMS
N = int(sys.argv[1]); label = sys.argv[2]; famlib.NN[0] = N; fam = FAMS['W4 + B4 end gap>=5']; S = Setting(N); k2 = S.k ** 2
def nu_of(A, honly=True):
    fl = A['facets']; iota = A['iota']; rels = []
    for a, b, c in tri_cycles(S, A):
        if not fam(b - a, 4, a, b): continue
        hs = [t for t in c if fl[t] in iota]
        for q in itertools.combinations(hs, 4):           # keeps cyclic order of c
            if abs(sum(iota[fl[t]] * (-1) ** p for p, t in enumerate(q))) == 4: rels.append(frozenset(q))
    rels = sorted(set(rels), key=sorted)
    if not rels: return 0, 0
    H = sorted({t for r in rels for t in r}); hi = {t: i for i, t in enumerate(H)}
    M = np.zeros((len(H), len(rels)))
    for j, r in enumerate(rels):
        for t in r: M[hi[t], j] = 1
    res = milp(-np.ones(len(rels)), constraints=LinearConstraint(M, -np.inf, 1), integrality=np.ones(len(rels)), bounds=Bounds(0, 1))
    return int(round(-res.fun)), len(rels)
tab = collections.Counter(); worst = collections.Counter(); bad = []; n = 0
for f in sys.argv[3:]:
    for C in json.load(open(f)):
        fac = set(C['facets']); A = S.analyse(fac); U = A['U']; n += 1
        if U <= k2: continue
        nu, nr = nu_of(A); b = U - 2 * nu; tab[(U, b)] += 1
        if b > k2 - 1: bad.append((U, nu, b))
print(label, 'states', n, '| (U, U - 2 nu) table:', dict(sorted(tab.items())), '| states with U - 2nu > k^2 - 1:', len(bad), bad[:6], '| > k^2:', sum(x[2] > k2 for x in bad))
