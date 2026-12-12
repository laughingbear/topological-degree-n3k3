"""Greedy unit selection.  Units: Q = single F* relation, 4 H-facets with matching signs; C = two relations on different faces, each with
3 matching H-facets and one shared non-H facet f with opposite signs (H-disjoint).  Greedy picks units H-disjointly in a fixed order.
Orders: 'EQ' end-block quads, then window quads, then chains; 'WQ' windows first; 'CH' chains first."""
import sys, json, collections, itertools
from lib361 import *
from cleanpack import relations
def units(X):
    R = relations(X); Q = [r for r in R if len(r['H']) == 4]
    half = [r for r in R if len(r['H']) == 3 and len(r['NH']) == 1]
    C = []
    for r1, r2 in itertools.combinations(half, 2):
        (f1, s1), (f2, s2) = r1['NH'][0], r2['NH'][0]
        if f1 == f2 and s1 == -s2 and r1['ab'] != r2['ab'] and not set(r1['H']) & set(r2['H']):
            C.append(dict(ab=(r1['ab'], r2['ab']), H=r1['H'] + r2['H'], f=f1))
    return Q, C
def isend(ab, N): a, b = ab; return b != a + 3
def greedy(X, order):
    Q, C = units(X); N = X.N
    if order == 'EQ': L = [q for q in Q if isend(q['ab'], N)] + [q for q in Q if not isend(q['ab'], N)] + C
    elif order == 'WQ': L = [q for q in Q if not isend(q['ab'], N)] + [q for q in Q if isend(q['ab'], N)] + C
    else: L = C + Q
    used = set(); n = 0
    for u in L:
        if used & set(u['H']): continue
        used |= set(u['H']); n += 1
    return n
if __name__ == '__main__':
    N = int(sys.argv[1]); k2 = ((N - 2) // 2) ** 2; seen = set(); res = collections.Counter(); tot = 0
    for f in sys.argv[2:]:
        for s in json.load(open(f)):
            key = frozenset(s['facets'])
            if key in seen: continue
            seen.add(key); X = Cx(N, s['facets'])
            if X.U <= k2: continue
            tot += 1; need = (X.U - k2 + 1) // 2
            for o in ('EQ', 'WQ', 'CH'):
                if greedy(X, o) < need: res[o + ' fails'] += 1
    print('N', N, 'states', tot, dict(res))
