import comb, patsearch, pat10
from collections import Counter
cnt = Counter()
for fn in ['sph10.txt', 'sph11.txt', 'sph12.txt']:
    for k, ln in enumerate(open('../data/' + fn)):
        t = ln.split()
        F = [tuple(int(a) for a in s.split(',')) for s in t[1:]]; V = max(max(f) for f in F) + 1
        r = comb.analyse(F, V)
        if patsearch.find(r['d3'], V): cnt[fn] += 1
        if k > 600: break
print('spheres (first ~600 per file) containing the full pattern:', dict(cnt))
# positive control on a real shape with a 3-edge sub-pattern
import geo
full = pat10.PAT
pat10.PAT[:] = full[:3]
ln = open('../data/neighborly11_4inscribed.txt').readline()
hits = 0
for ln in list(open('../data/neighborly11_4inscribed.txt'))[:200]:
    _, P = geo.parse_fraclist(ln); chi = geo.chirotope(P); r = comb.analyse(geo.facets(chi, 11), 11)
    hits += patsearch.find(r['d3'], 11)
print('3-edge sub-pattern found in', hits, 'of 200 V=11 shapes (control that the search works)')
