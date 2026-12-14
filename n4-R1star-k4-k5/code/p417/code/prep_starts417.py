
"""P417: build the start list for walk417 (chirotope sign strings, triples in lex order).  usage: prep_starts417.py MATHLAB OUT.json [KILL.json]"""
import sys, os, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'ref17'))
from core17 import *
ML, OUTP = sys.argv[1], sys.argv[2]; KILL = sys.argv[3] if len(sys.argv) > 3 else None
TR = list(itertools.combinations(range(10), 3))
def cs(G): C = Chi.from_G(G); return ''.join('+' if C.tab[t] > 0 else '-' for t in TR)
S = [dict(name='thmC4', pri=1, chi=cs(thmC_G(4)))]
d = json.load(open(os.path.join(ML, 'p412/out/famH412_climbfrom_p408k4_s4161.json')))[6]; S.append(dict(name='eq_s4161_U18', pri=1, chi=cs(parse_g(d['g']))))
if KILL:
    kd = json.load(open(KILL)); kd = kd if isinstance(kd, list) else list(kd.values())
    for q, e in enumerate(kd):
        g = e['g'] if isinstance(e, dict) else e
        S.append(dict(name='kill416_%d' % q, pri=1, chi=cs(parse_g(g)), g=[[str(z) for z in r] for r in g]))
for src in ('p408', 'p407'):
    for q, dd in enumerate(load_list(os.path.join(ML, '%s/out/samples%s_k4.json' % (src, src[1:])))):
        if len(dd['g']) == 10: S.append(dict(name='%s_%d' % (src, q), pri=0, chi=cs(parse_g(dd['g']))))
json.dump(S, open(OUTP, 'w')); print('starts: %d (%d priority)' % (len(S), sum(s['pri'] for s in S)))
