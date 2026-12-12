"""classify units (connected components of relations linked by shared facets) in the V = 9 F* certificates."""
import sys, json, collections
from lib361 import *
N = int(sys.argv[1]); C = json.load(open(sys.argv[2])); k = (N - 2) // 2; n = N - 1
def cellpairs(a, b): return [(a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)]
stat = collections.Counter(); ex = {}
for ci, c in enumerate(C):
    X = Cx(N, c['facets']); fl = X.fl
    rels = c['relations']; R = len(rels)
    par = list(range(R))
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for i in range(R):
        for j in range(i + 1, R):
            if set(rels[i]['q']) & set(rels[j]['q']): par[f(i)] = f(j)
    comps = collections.defaultdict(list)
    for i in range(R): comps[f(i)].append(i)
    desc = []
    for cc in comps.values():
        parts = []
        for i in cc:
            r = rels[i]; a, b = r['a'], r['b']; cnt = sum(p in X.H for p in cellpairs(a, b) if p[1] <= n)
            nH = sum(fl[t] in X.S.H for t in r['q'])
            parts.append(f"{tname(N,a,b)}[c{cnt},H{nH}]")
        # shared facets
        sh = collections.Counter(t for i in cc for t in rels[i]['q'])
        shn = [X.name(t) for t, m in sh.items() if m > 1]
        desc.append('+'.join(sorted(parts)) + ('<' + ','.join(shn) + '>' if shn else ''))
    key = (c['U'], ' | '.join(sorted(desc)))
    stat[key] += 1; ex.setdefault(key, ci)
for key, m in sorted(stat.items()): print(m, key, 'ex#', ex[key])
