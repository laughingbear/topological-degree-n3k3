
"""P417: start list at k = 5 (N = 12) for walkLP417: Theorem C k = 5 and the P407/P408 k = 5 samples.  usage: prep_starts417_k5.py MATHLAB OUT.json"""
import sys, os, json, itertools
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
from core17 import *
ML, OUTP = sys.argv[1], sys.argv[2]; TR = list(itertools.combinations(range(12), 3))
def cs(G): C = Chi.from_G(G); return ''.join('+' if C.tab[t] > 0 else '-' for t in TR)
S = [dict(name='thmC5', pri=1, chi=cs(thmC_G(5)))]
for src in ('p408', 'p407'):
    for q, dd in enumerate(load_list(os.path.join(ML, '%s/out/samples%s_k5.json' % (src, src[1:])))):
        if len(dd['g']) == 12: S.append(dict(name='%s_k5_%d' % (src, q), pri=0, chi=cs(parse_g(dd['g']))))
json.dump(S, open(OUTP, 'w')); print('starts: %d' % len(S))
