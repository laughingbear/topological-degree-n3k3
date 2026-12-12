"""P370: window configurations at block-window (BW) edges.  For each BW edge in bw369 output: which of the window's six H-pairs cross
(window W(s'), a = 2s'-1: (a,a+2)=t4t5 [S(s')], (a,a+3)=t2t5, (a,a+4)=t2t3, (a+1,a+3)=t0t5, (a+1,a+4)=t0t3, (a+2,a+4)=t0t1 [S(s'+1)]),
the window cycle in t-notation (H = name, S = shared, n = other), and delta.  Tabulated by (kind, delta, crossing set, cycle).
usage: python3 wconf370.py bw369_output.json [more.json] OUT.log"""
import sys, os, json, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R
tab = collections.Counter()
for fn in sys.argv[1:-1]:
    for r in json.load(open(fn)):
        if not r['bw']:
            continue
        g = [tuple(Fr(x) for x in v) for v in r['g']]
        cp = R.crossing_pairs(g)
        for e in r['bw']:
            s, kind = e['s'], e['kind']
            sp = s + 1 if kind == 'X' else s
            a = 2*sp - 1
            T = R.T_of(a, a + 3)
            Q = (2*s, 2*s + 3, 2*s + 4, 2*s + 5) if kind == 'X' else (2*s - 2, 2*s - 1, 2*s, 2*s + 3)
            names = {(a, a+2): 'Sl', (a, a+3): 'a3', (a, a+4): 'a4', (a+1, a+3): 'b3', (a+1, a+4): 'b4', (a+2, a+4): 'Su'}
            cr = tuple(sorted(nm for p, nm in names.items() if p in cp))
            pos = {x: i for i, x in enumerate(T)}
            Hm = {R.S(*p): nm for p, nm in names.items() if p in cp}
            Qm = R.mask(Q)
            cyc = []
            for ed in R.cycle_from_path(g, T):
                m = R.Qmask_of_edge(T, ed)
                cyc.append('t%dt%d:%s' % (pos[ed[0]], pos[ed[1]], 'S' if m == Qm else Hm.get(m, 'n')))
            # rotate so the cycle starts at S, then orient so that the next edge contains the shared edge's 'row' vertex
            i = [c.endswith(':S') for c in cyc].index(True)
            cyc = cyc[i:] + cyc[:i]
            tab[(kind, e['delta'], ' '.join(cr), ' '.join(cyc))] += 1
with open(sys.argv[-1], 'w') as fh:
    for kk in sorted(tab, key=lambda x: (x[0], x[1], -tab[x])):
        fh.write('%s delta=%s cross={%s} cycle: %s   [%d]\n' % (kk[0], kk[1], kk[2], kk[3], tab[kk]))
print(open(sys.argv[-1]).read()[:9000])
