"""P394 summary of ends394 outputs: failures, tight states, slack split on (L_iso)-tight states.
usage: python3 sum394.py OUT.log FILE.json[,FILE.json..]"""
import sys, json, collections
from fractions import Fraction as Fr
logf, files = sys.argv[1], sys.argv[2].split(',')
L = open(logf, 'w')
def log(s): L.write(s + '\n'); print(s)
log('# command: python3 sum394.py ' + ' '.join(sys.argv[1:]))
rows = [r for f in files for r in json.load(open(f))['rows']]
G = ('census', 'kill', 'bound', 'ref')
log('states: %s' % dict(collections.Counter(r['group'] for r in rows)))
pos = collections.Counter((r['group'], p, s) for r in rows for (_, p, s) in r['iso'])
log('iso B3 by (group, position, cycle ports): %s' % sorted(pos.items()))
log('max k by group: %s' % {g: max([r['k'] for r in rows if r['group'] == g] or [0]) for g in G})
LAWS = ['Liso', 'D_row', 'D_col', 'X_row', 'X_col', 'L_row', 'L_col', 'Ua_row', 'Ua_col', 'Ub_row', 'Ub_col', 'Cpp']
for g in G:
    R = [r for r in rows if r['group'] == g]
    if not R: continue
    log('== %s (%d states)' % (g, len(R)))
    for law in LAWS:
        vals = [Fr(r[law]) for r in R if law in r]
        if not vals: continue
        log('  %-7s tested %6d  fail %6d  tight %6d  min slack %s' % (law, len(vals), sum(v < 0 for v in vals), sum(v == 0 for v in vals), min(vals)))
    lt = [r for r in R if Fr(r['Liso']) == 0]
    if lt:
        sp = collections.Counter((r['D_row'], r['D_col']) for r in lt)
        log('  (L_iso)-tight states %d: (D_row, D_col) slack pairs %s' % (len(lt), sorted(sp.items(), key=lambda x: -x[1])[:12]))
        spx = collections.Counter((r.get('X_row'), r.get('X_col')) for r in lt)
        log('  (L_iso)-tight: (X_row, X_col) pairs %s' % sorted(spx.items(), key=lambda x: -x[1])[:12])
        both = collections.Counter(tuple(sorted({p for _, p, _ in r['iso']})) for r in lt)
        log('  (L_iso)-tight: which ends carry iso B3 %s' % sorted(both.items()))
    for law in ('D_row', 'D_col', 'X_row', 'X_col', 'L_row', 'L_col', 'Ua_row', 'Ua_col'):
        bad = [r for r in R if law in r and Fr(r[law]) < 0]
        for r in bad[:2]:
            log('  FAIL %s: %s k=%d U0=%d n3iso=%d net=%d Liso=%s D=(%s,%s) X=(%s,%s) L=(%s,%s) iso=%s%s' % (
                law, r['name'], r['k'], r['U0'], r['n3iso'], r['net'], r['Liso'], r['D_row'], r['D_col'], r.get('X_row'),
                r.get('X_col'), r['L_row'], r['L_col'], r['iso'], (' g=%s' % r['g']) if 'g' in r else ''))
L.close()
