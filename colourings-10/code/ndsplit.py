# Version 4 check (2026-12-07): the "0" column of the non-degenerate rows of Table 1, split as suggested by Q. Wang.
# A map is non-degenerate if it is injective on every facet AND onto (every facet of the target simplex is hit).
# For every ten-vertex 3-sphere, independently of census.c, enumerate all proper 5-colourings (= partitions of the
# vertex set into exactly five independent sets of the graph), and record
#   - whether any proper 5-colouring exists,
#   - whether any proper 5-colouring is onto (each colour class is avoided by some facet),
#   - the largest |degree| over proper colourings, and over onto proper colourings.
# The largest |degree| over proper colourings is compared with census.c's column bestND (data/c10a, c10b).
# Usage: python3 code/ndsplit.py    (about two minutes; stdlib only). Exits with a nonzero status on any mismatch.
import gzip, json, os, sys, itertools
from collections import Counter
PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(PKG, 'code'))
from common import orient, degrees
L = json.load(gzip.open(os.path.join(PKG, 'data/spheres10.json.gz')))
poly = set(json.load(open(os.path.join(PKG, 'data/polytopal_indices.json'))))
census = {}
for fn in ('c10a.txt.gz', 'c10b.txt.gz'):
    for line in gzip.open(os.path.join(PKG, 'data', fn), 'rt'):
        p = line.split(); census[int(p[0])] = int(p[3])

def partitions(V, edges):
    """all partitions of range(V) into exactly 5 non-empty independent sets"""
    out = []
    def rec(v, blocks):
        if v == V:
            if len(blocks) == 5: out.append([list(b) for b in blocks])
            return
        if len(blocks) + (V - v) < 5: return
        for b in blocks:
            if all((min(u, v), max(u, v)) not in edges for u in b):
                b.append(v); rec(v + 1, blocks); b.pop()
        if len(blocks) < 5:
            blocks.append([v]); rec(v + 1, blocks); blocks.pop()
    rec(0, [])
    return out

rows = []
for i, F in enumerate(L):
    F = [tuple(f) for f in F]
    edges = {e for f in F for e in itertools.combinations(f, 2)}
    P = partitions(10, edges)
    has_proper = bool(P); has_onto = False; mx_proper = 0; mx_onto = None
    if P:
        eps = orient(F)
        for blocks in P:
            col = [0] * 10
            for k, b in enumerate(blocks):
                for v in b: col[v] = k
            dg = degrees(F, eps, col); assert len(set(dg)) == 1, (i, dg)
            d = abs(dg[0]); mx_proper = max(mx_proper, d)
            onto = all(any(all(col[v] != k for v in f) for f in F) for k in range(5))
            if onto:
                has_onto = True; mx_onto = d if mx_onto is None else max(mx_onto, d)
            else:
                assert d == 0, (i, 'non-onto proper colouring of nonzero degree')
    rows.append((i, has_proper, has_onto, mx_proper, mx_onto))

bad = [r[0] for r in rows if r[3] != census[r[0]]]
print('spheres:', len(rows), '| max |deg| over proper colourings agrees with census.c bestND on all:', not bad, bad[:5])
if bad:
    sys.exit(f'FAIL: {len(bad)} spheres disagree with census.c bestND')
for name, sel in (('all spheres', lambda i: True), ('polytopal', lambda i: i in poly), ('non-polytopal', lambda i: i not in poly)):
    R = [r for r in rows if sel(r[0])]
    no_proper = sum(1 for r in R if not r[1])
    proper_not_onto = sum(1 for r in R if r[1] and not r[2])
    no_nd = no_proper + proper_not_onto
    zero_max = sum(1 for r in R if r[2] and r[4] == 0)
    pos = Counter(r[4] for r in R if r[2] and r[4] > 0)
    print(f'{name}: {len(R)} spheres | no non-degenerate map: {no_nd} (no proper 5-colouring {no_proper}, proper but none onto '
          f'{proper_not_onto}) | non-degenerate maps exist, max |deg| 0: {zero_max} | max |deg| > 0: {sorted(pos.items())}')
