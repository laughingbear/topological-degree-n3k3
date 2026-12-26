import comb, sys
from collections import Counter
from itertools import combinations
for fn in ['sph10.txt', 'sph11.txt', 'sph12.txt']:
    agg = Counter(); best = 0; firstE3ok = 0; n = 0
    for ln in open('../data/'+fn):
        t = ln.split()
        if not t: continue
        F = [tuple(int(a) for a in s.split(',')) for s in t[1:]]
        V = max(max(f) for f in F)+1
        # pseudomanifold check: every triangle in exactly 2 facets
        tri = Counter(tr for f in F for tr in combinations(sorted(f), 3))
        if any(c != 2 for c in tri.values()): agg['not_pm'] += 1
        r = comb.analyse(F, V); n += 1
        m = r['m']
        if r['E'] != V*(V-1)//2: agg['not_all_edges'] += 1
        if int(t[0]) == r['E3']: firstE3ok += 1
        if not (3*r['E3'] == r['F'] - m[0] + m[2] and sum(m[3:]) == 0): agg['id_fail'] += 1
        if r['r2_fail']: agg['R2_fails_in_shapes'] += 1
        if 2*r['E3'] > r['F']: agg['above_F/2'] += 1
        best = max(best, r['E3'])
    print(fn, 'n', n, 'V', V, 'F', r['F'], 'first number = E3:', firstE3ok, dict(agg), 'max E3', best)
