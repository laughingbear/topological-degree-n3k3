"""P371: for every parity block B(s,t) whose cycle contains both its X-lower facet X(s,t) (edge t0t1) and its Y-upper facet
Y(s,t-1) (edge t4t5): is D_X = sgn det(g_{2t-1},g_{2t},g_{2t+1}) equal to D_Y = sgn det(g_{2s-2},g_{2s-1},g_{2s})?  Tabulated by the
tile's crossing pattern (which of (a,b),(a,b+1),(a+1,b),(a+1,b+1) cross) and whether t0t1, t4t5 are adjacent to the H-edges.
Also the other mixed pair: Y-lower Y(s,t) (t3t4) with X-upper X(s-1,t) (t1t2).  Exact (reflib8).
usage: python3 xy371.py OUT.log FILE [...] [--every n]"""
import sys, os, json, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R
args = sys.argv[1:]; every = 1
if '--every' in args:
    i = args.index('--every'); every = int(args[i + 1]); del args[i:i + 2]
out, files = args[0], args[1:]
tal = collections.Counter(); seen = set()
for fn in files:
    D0 = json.load(open(fn))
    if isinstance(D0, dict):
        D0 = D0.get('states') or D0.get('tight') or []
    for idx, r in enumerate(D0):
        if idx % every:
            continue
        key = json.dumps(r['g'])
        if key in seen:
            continue
        seen.add(key)
        g = [tuple(Fr(x) for x in v) for v in r['g']]
        N = len(g); k = (N - 2) // 2
        cp = R.crossing_pairs(g)
        for s in range(1, k + 1):
            for t in range(s + 2, k + 1):
                a, b = 2*s - 1, 2*t
                T = R.T_of(a, b)
                edges = {frozenset(e) for e in R.cycle_from_path(g, T)}
                pat = ''.join('1' if p in cp else '0' for p in [(a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)])
                DX = R.sgn(R.det3(g[b - 1], g[b], g[b + 1])); DY = R.sgn(R.det3(g[a - 1], g[a], g[a + 1]))
                e01, e45, e34, e12 = frozenset((a - 1, a)), frozenset((b, b + 1)), frozenset((b - 1, b)), frozenset((a, a + 1))
                if e01 in edges and e45 in edges and s >= 1 and t >= s + 2:
                    tal['Xlow+Yup pattern %s: %s' % (pat, 'DX=DY' if DX == DY else 'DX!=DY')] += 1
                if e34 in edges and e12 in edges:
                    tal['Ylow+Xup pattern %s: %s' % (pat, 'DX=DY' if DX == DY else 'DX!=DY')] += 1
with open(out, 'w') as fh:
    fh.write('states %d\n' % len(seen))
    for kk in sorted(tal):
        fh.write('%s %d\n' % (kk, tal[kk]))
print(open(out).read())
