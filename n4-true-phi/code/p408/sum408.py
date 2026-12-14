"""P408 summary (exact results in p408/out).  usage: python p408/sum408.py [partial]   (cwd work/)"""
import json, glob, collections, sys
rows = []
for f in sorted(glob.glob('p408/out/exact407_k*_sh*.json')): rows += json.load(open(f))
L = open('p408/out/sum408%s.log' % ('_partial' if len(sys.argv) > 1 else ''), 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p408/sum408.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
log('rows %d, unsolved %d, MILP-only %d, R^4 mismatch %d' % (len(rows), sum(r.get('phi') is None for r in rows), sum(r.get('phi') is not None and not r.get('verified') for r in rows), sum(r.get('phi') is not None and r.get('x4') != r['phi'] for r in rows)))
for k in (4, 5, 6):
    K2 = k * k; R = [r for r in rows if r['k'] == k and r.get('phi') is not None]
    if not R: continue
    up = [r for r in R if r['U'] > K2]
    log('k %d: %d solved, %d with U > k^2 (U - k^2 from %d to %d)' % (k, len(R), len(up), min(r['U'] - K2 for r in up), max(r['U'] - K2 for r in up)))
    log('  R1* (Phi <= k^2) violations: %d | (T) (U > k^2 and Phi = k^2): %d | J2 (Phi <= k^2 - 2) violations: %d | J3 (Phi <= k^2 - 3) violations: %d'
        % (sum(r['phi'] > K2 for r in R), sum(r['U'] > K2 and r['phi'] == K2 for r in R), sum(r['phi'] > K2 - 2 for r in up), sum(r['phi'] > K2 - 3 for r in up)))
    log('  min slack k^2 - Phi over U > k^2: %d' % min(K2 - r['phi'] for r in up))
    mx = collections.defaultdict(lambda: -999)
    for r in up: mx[r['U'] - K2] = max(mx[r['U'] - K2], r['phi'] - K2)
    log('  max Phi - k^2 per U - k^2 (U > k^2): %s' % sorted(mx.items()))
    log('  slack histogram over U > k^2: %s' % sorted(collections.Counter(K2 - r['phi'] for r in up).items()))
    lo = [r for r in R if r['U'] <= K2]
    log('  U <= k^2: %d paths, max Phi - U = %s (Phi <= U always)' % (len(lo), max((r['phi'] - r['U'] for r in lo), default=None)))
