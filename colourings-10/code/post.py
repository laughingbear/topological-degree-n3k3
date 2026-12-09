# Summarise census.c output on the 10-vertex census.   python3 post.py c10a.txt c10b.txt [polytopal_indices.json]
import sys, json
from collections import Counter
rows = []
for fn in sys.argv[1:3]:
    op = __import__('gzip').open if fn.endswith('.gz') else open
    for line in op(fn, 'rt'):
        p = line.split(); rows.append((int(p[0]), int(p[1]), int(p[2]), int(p[3]), int(p[4], 16), int(p[5], 16), p[6][2:], p[7][2:]))
rows.sort(); idx = [r[0] for r in rows]
print('spheres processed:', len(rows), '| complete 0..247881:', idx == list(range(247882)))
print('max |deg| over all colourings, by sphere:', sorted(Counter(r[2] for r in rows).items()))
# bestND (column 4): max |deg| over facet-injective colourings, and 0 also when there are none; so 0 alone does not
# separate 'no non-degenerate map' from 'non-degenerate maps of degree 0' (Table 1) -- code/ndsplit.py does that.
print('bestND = max |deg| over facet-injective colourings (0 also if none; see ndsplit.py for the none/0 split):', sorted(Counter(r[3] for r in rows).items()))
a = n = 0
for r in rows: a |= r[4]; n |= r[5]
print('attained |deg| (all):', [d for d in range(64) if a >> d & 1], '| (facet-injective):', [d for d in range(64) if n >> d & 1])
for d in (4, 5, 6):
    S = [r for r in rows if r[4] >> d & 1]; print(f'degree {d} attained on {len(S)} spheres; first: #{S[0][0]}')
print('spheres with max >= 5:', [(r[0], r[1], r[2], r[3], r[6]) for r in rows if r[2] >= 5])
print('non-degenerate degree by facet count (deg, facets, count):', sorted(Counter((r[3], r[1]) for r in rows if r[3] > 0).items()))
if len(sys.argv) > 3:
    poly = set(json.load(open(sys.argv[3])))
    for name, P in (('polytopal', True), ('non-polytopal', False)):
        S = [r for r in rows if (r[0] in poly) == P]
        print(f'{name}: {len(S)} spheres; max all: {sorted(Counter(r[2] for r in S).items())}; facet-injective (bestND): {sorted(Counter(r[3] for r in S).items())}')
    print('non-polytopal with a non-degenerate map of nonzero degree:', [(r[0], r[3], r[7]) for r in rows if r[0] not in poly and r[3] > 0])
open('nd_candidates.txt', 'w').write(''.join(f'{r[0]} {r[3]} {r[7]}\n' for r in rows if r[3] > 0))
