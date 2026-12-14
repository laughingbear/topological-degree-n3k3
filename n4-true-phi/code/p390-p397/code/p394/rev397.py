"""P397: exhaustive check that order reversal (with sign eps) mirrors the face cycle of every 6-label chirotope.
usage: python3 rev397.py LOG"""
import sys, os, time, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p378', 'code'))
import rlib10 as L
logf = sys.argv[1]; F = open(logf, 'w'); t0 = time.time()
def log(s): F.write(s + '\n'); F.flush(); print(s, flush=True)
log('# command: python3 rev397.py ' + ' '.join(sys.argv[1:]))
CH = L.enumerate_chirotopes6(); log('chirotopes: %d' % len(CH))
def chi_of(v): return L.Chi(6, {t: v[i] for i, t in enumerate(L.TRI6)})
tal = collections.Counter()
for v in CH:
    chi = chi_of(v); cyc = set(tuple(e) for e in L.face_cycle6(chi))
    mir = {(5 - j, 5 - i) for (i, j) in cyc}
    for eps in (1, -1):
        rv = L.Chi(6, {(a, b, c): -eps * chi(5 - c, 5 - b, 5 - a) for (a, b, c) in L.TRI6})
        ok = set(tuple(e) for e in L.face_cycle6(rv)) == mir
        tal[(eps, 'ok')] += ok; tal[(eps, 'n')] += 1
        if ok:
            for kind in ('B', 'W'):
                d0 = L.face_data6(chi, kind); d1 = L.face_data6(rv, kind)
                for e, (nm, io) in d0['H'].items():
                    e2 = (5 - e[1], 5 - e[0]); tal[(eps, kind, 'iota same' if d1['H'][e2][1] == io else 'iota flipped')] += 1
                tal[(eps, kind, 'DX->DY same' if d1['DY'] == d0['DX'] else 'DX->DY flipped')] += 1
for eps in (1, -1):
    log('eps=%+d: face cycles mirrored on %d of %d chirotopes' % (eps, tal[(eps, 'ok')], tal[(eps, 'n')]))
    log('   descriptive signs: %s' % sorted((k[1:], v) for k, v in tal.items() if k[0] == eps and len(k) == 3))
log('elapsed %.0f s' % (time.time() - t0)); F.close()
