"""CHECK of batch-13 part B: the referee's clean k = 7 counterexample, rebuilt with exact signs and run through our own drivers.
usage: python3 check_ce391.py COUNTEREXAMPLE.json LOG"""
import sys, os, json, itertools
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'p389'))
import loc390 as L, offs389 as O
W = O.W
def det3(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])
if __name__ == '__main__':
    d = json.load(open(sys.argv[1])); log = open(sys.argv[2], 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
    N = d['N']; g = [[Fr(str(x)) for x in p] for p in d['g']]; tix = W.tix_of(N)
    ex = np.zeros(len(tix), dtype=np.int8); zero = 0
    for (a, b, c), i in tix.items():
        v = det3(g[a], g[b], g[c]); zero += v == 0; ex[i] = 1 if v > 0 else -1
    fl = W.chi_vec_from_coords(np.array(d['g'], dtype=float), tix)
    log.write('N %d, triples %d, zero determinants %d, float signs agree with exact: %s\n' % (N, len(tix), zero, fl is not None and bool((fl == ex).all())))
    fc, st, dem, snk, info = L.analyse(ex, N, tix)
    log.write('k %d U0 %d n3iso %d (L_iso) slack %d\n' % (info['k'], info['U0'], info['n3iso'], info['slack']))
    log.write('isolated B3 (position, location): %s\n' % dem)
    log.write('sinks (type, positions, capacity): %s\n' % snk)
    for name, S in (('all 75 classes', L.ALL), ('all R + all B1', L.RB1)):
        need = next((f for f in range(0, 8) if O.paid(st, S, f)), None)
        log.write('%s, radius 2: free units needed %s; with 2 free units: %s\n' % (name, need, 'paid' if O.paid(st, S, 2) else 'NOT PAID'))
    log.write('referee file says: need_all75 %s, need_RB1 %s, slack %s, iso %s\n' % (d['need_all75'], d['need_RB1'], d['slack'], d['iso']))
    log.close(); print(open(sys.argv[2]).read())
