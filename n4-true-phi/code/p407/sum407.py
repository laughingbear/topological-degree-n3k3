"""P407 summary of the exact results (the analysis printed in chat, as a logged driver).  usage: python p407/sum407.py   (cwd work/)"""
import json, glob, collections, os
D = 'p407/out/'; rows = []
for f in sorted(glob.glob(D + 'exact407_k*_sh*.json')): rows += json.load(open(f))
L = open(D + 'sum407.log', 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p407/sum407.py   (cwd work/)')
log('rows %d, unsolved %d, MILP-only %d, R^4 mismatch %d' % (len(rows), sum(r.get('phi') is None for r in rows), sum(r.get('phi') is not None and not r.get('verified') for r in rows), sum(r.get('x4', r.get('phi')) != r.get('phi') for r in rows)))
for k in (4, 5):
    K2 = k * k; R = [r for r in rows if r['k'] == k and r.get('phi') is not None]; up = [r for r in R if r['U'] > K2]
    log('k %d: %d paths; U > k^2 on %d (classes %s)' % (k, len(R), len(up), dict(collections.Counter(r['cls'] for r in up))))
    log('  R1* violations %d; (T) violations %d; Phi = k^2 on %d paths, all with U = k^2: %s' % (sum(r['phi'] > K2 for r in R), sum(r['U'] > K2 and r['phi'] == K2 for r in R), sum(r['phi'] == K2 for r in R), all(r['U'] == K2 for r in R if r['phi'] == K2)))
    log('  L2 (2Phi + U <= 3k^2) fails on %d; L3 (Phi <= 2k^2 - U) fails on %d: %s' % (sum(2 * r['phi'] + r['U'] > 3 * K2 for r in R), sum(r['phi'] > 2 * K2 - r['U'] for r in R), [(r['cls'], r['U'] - K2, r['phi'] - K2) for r in R if r['phi'] > 2 * K2 - r['U']]))
    log('  min slack k^2 - Phi over U > k^2: %s; (U - k^2, Phi - k^2) there: %s' % (min(K2 - r['phi'] for r in up), sorted((r['U'] - K2, r['phi'] - K2) for r in up)))
    mx = collections.defaultdict(lambda: -999)
    for r in R: mx[r['U'] - K2] = max(mx[r['U'] - K2], r['phi'] - K2)
    log('  max Phi - k^2 per U - k^2: %s' % sorted(mx.items()))
    log('  paths with U <= k^2 and Phi = U (all-iota realisable): %d of %d' % (sum(r['phi'] == r['U'] for r in R if r['U'] <= K2), sum(r['U'] <= K2 for r in R)))
    C = [r for r in R if r['cls'] == 'C']
    for sc in (0.003, 0.01, 0.03, 0.1):
        cs = [r for r in C if r['par']['scale'] == sc]
        log('  C scale %.3f: n %d, U = k^2 %d, U > k^2 %d, Phi = k^2 %d, Phi = U on all: %s' % (sc, len(cs), sum(r['U'] == K2 for r in cs), sum(r['U'] > K2 for r in cs), sum(r['phi'] == K2 for r in cs), all(r['phi'] == r['U'] for r in cs)))
