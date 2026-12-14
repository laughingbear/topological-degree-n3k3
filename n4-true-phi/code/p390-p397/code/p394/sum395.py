"""P395 summary. usage: python3 sum395.py OUT.log FILE.json[,..]"""
import sys, json, collections
logf, files = sys.argv[1], sys.argv[2].split(',')
L = open(logf, 'w')
def log(s): L.write(s + '\n'); print(s)
log('# command: python3 sum395.py ' + ' '.join(sys.argv[1:]))
rows = [r for f in files for r in json.load(open(f))['rows']]
for g in ('census', 'kill', 'bound', 'ref'):
    R = [r for r in rows if r['group'] == g]
    if not R: continue
    n = len(R)
    log('== %s: %d states (k %d-%d)' % (g, n, min(r['k'] for r in R), max(r['k'] for r in R)))
    log('  (a) identity mismatches %d; label-set problems %d' % (sum(r['mism'] for r in R), sum(r['lab_extra'] + r['lab_missing'] for r in R)))
    log('  (b) game > gP1 + R1: %d; game > gPk + Rk: %d' % (sum(r['game'] > r['gP1'] + r['R1'] for r in R), sum(r['game'] > r['gPk'] + r['Rk'] for r in R)))
    log('  (c) R1 > 0: %d (hist %s); Rk > 0: %d (hist %s); min(R1,Rk) > 0: %d' % (
        sum(r['R1'] > 0 for r in R), sorted(collections.Counter(r['R1'] for r in R).items()),
        sum(r['Rk'] > 0 for r in R), sorted(collections.Counter(r['Rk'] for r in R).items()), sum(min(r['R1'], r['Rk']) > 0 for r in R)))
    b1 = [r['gP1'] + r['R1'] for r in R]; bk = [r['gPk'] + r['Rk'] for r in R]
    log('  (d) gP1 + R1 > 0: %d (max %d); (e) gPk + Rk > 0: %d (max %d); (f) min of the two > 0: %d' % (
        sum(b > 0 for b in b1), max(b1), sum(b > 0 for b in bk), max(bk), sum(min(a, b) > 0 for a, b in zip(b1, bk))))
    log('  (g) gap first end (gP1 + R1 - game): %s' % sorted(collections.Counter(r['gP1'] + r['R1'] - r['game'] for r in R).items()))
    log('      gap last end: %s' % sorted(collections.Counter(r['gPk'] + r['Rk'] - r['game'] for r in R).items()))
    log('      game hist %s' % sorted(collections.Counter(r['game'] for r in R).items()))
    for r in [r for r in R if min(r['gP1'] + r['R1'], r['gPk'] + r['Rk']) > 0][:3]:
        log('  BOTH ENDS FAIL: %s k=%d game=%d gP1=%d R1=%d gPk=%d Rk=%d' % (r['name'], r['k'], r['game'], r['gP1'], r['R1'], r['gPk'], r['Rk']))
L.close()
