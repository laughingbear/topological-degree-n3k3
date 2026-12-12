"""P366 step 3: column increments.  For each stored state (k >= 4): parity LP of the full path, of the path without its last
two labels (g_0..g_{N-3}), and without its first two labels (relabelled g_2..g_{N-1}).  Column lemma (back): full - back
<= 2k - 1.  usage: python3 z3.py Z0.json OUT.log"""
import sys, os, json, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R
res = json.load(open(sys.argv[1]))
tal = collections.defaultdict(collections.Counter)
worst = {}
for r in res:
    k = r['k']; V = r['V']
    g = [tuple(Fr(x) for x in v) for v in r['g']]
    full = r['par']
    back, _ = R.family_lp_from_path(g[:-2], R.parity_faces(k - 1))
    front, _ = R.family_lp_from_path(g[2:], R.parity_faces(k - 1))
    ib, i_f = round(full - back, 6), round(full - front, 6)
    tal[V][('back inc - (2k-1)', round(ib - (2 * k - 1), 3))] += 1
    tal[V][('front inc - (2k-1)', round(i_f - (2 * k - 1), 3))] += 1
    tal[V][('min inc - (2k-1)', round(min(ib, i_f) - (2 * k - 1), 3))] += 1
with open(sys.argv[2], 'w') as fh:
    for V in sorted(tal):
        for tag in ('back', 'front', 'min'):
            d = {kk[1]: v for kk, v in sorted(tal[V].items()) if kk[0].startswith(tag)}
            fh.write('V=%d %s inc-(2k-1): %s\n' % (V, tag, d))
print(open(sys.argv[2]).read())
