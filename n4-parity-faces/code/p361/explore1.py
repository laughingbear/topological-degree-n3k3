import sys, json, collections
from lib361 import *
N = 8; C = json.load(open('../p360/out/cert_V9_Fstar.json'))
alt_ok = 0; alt_bad = 0; nH = collections.Counter(); pat = collections.Counter()
for c in C:
    X = Cx(N, c['facets'])
    for ab, e in X.cyc.items():
        hs = [x['sig'] for x in e if x['H']]
        nH[len(hs)] += 1
        ok = all(hs[i] != hs[(i + 1) % len(hs)] for i in range(len(hs))) if len(hs) >= 2 else True
        if ok: alt_ok += 1
        else: alt_bad += 1; pat[(tname(N,*ab), ''.join('H' if x['H'] else '.' for x in e), ''.join('+' if s>0 else '-' for s in hs))] += 1
print('H-alternation around T-cycles: ok', alt_ok, 'bad', alt_bad); print('number of H per cycle', dict(nH)); print(pat.most_common(10))
