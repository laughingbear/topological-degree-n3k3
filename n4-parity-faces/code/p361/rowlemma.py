"""Row lemma test.  U12 = # crossing pairs with i in {1,2}; nu12 = max # H-disjoint quads in cells (1,b), b >= 6 (end-block quads at the
left end; they only use rows 1-2).  Row lemma (left): U12 - 2 nu12 <= 2k - 1.  Also the mirror (columns n-1, n) and the 'one from each end'
strip (row 1 + column n) with quads in cells (1,b) [needs row 2] -- reported as raw U1n."""
import sys, json, collections
from lib361 import *
from cleanpack import relations
N = int(sys.argv[1]); k = (N - 2) // 2; n = N - 1; seen = set(); worst = collections.Counter(); hist = collections.Counter()
def maxdisjoint(quads):
    best = 0
    import itertools
    for r in range(len(quads), 0, -1):
        for comb in itertools.combinations(quads, r):
            s = [t for q in comb for t in q]
            if len(s) == len(set(s)): return r
    return 0
for f in sys.argv[2:]:
    for s in json.load(open(f)):
        key = frozenset(s['facets'])
        if key in seen: continue
        seen.add(key); X = Cx(N, s['facets'])
        if X.U <= k * k: continue
        R = relations(X)
        L = [tuple(r['H']) for r in R if len(r['H']) == 4 and r['ab'][0] == 1 and r['ab'][1] >= 6]
        Rr = [tuple(r['H']) for r in R if len(r['H']) == 4 and r['ab'][1] == n - 1 and r['ab'][0] <= n - 6]
        U12 = sum(1 for (i, j) in X.H if i <= 2); Unn = sum(1 for (i, j) in X.H if j >= n - 1)
        vl = U12 - 2 * maxdisjoint(L) - (2 * k - 1); vr = Unn - 2 * maxdisjoint(Rr) - (2 * k - 1)
        worst['left'] = max(worst['left'], vl); worst['right'] = max(worst['right'], vr); worst['min(left,right)'] = max(worst['min(left,right)'], min(vl, vr))
        hist[(vl > 0, vr > 0)] += 1
print('N', N, 'states', len(seen), 'max excess over 2k-1:', dict(worst), 'violations (left>0,right>0):', dict(hist))
