"""P388 summary.  usage: python3 sum388.py NCG.json LOG"""
import sys, json, collections
nf, logf = sys.argv[1:3]
L = open(logf, 'w'); L.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
rows = json.load(open(nf))['rows']
DS = ['0', '1', '2', '3', '4', '99']
for src in ('census', 'kill'):
    rs = [r for r in rows if r['src'] == src]
    if not rs: continue
    L.write('== %s: %d states; block crossing mismatches %d; Euler fails %d\n' % (src, len(rs), sum(r['cmis'] for r in rs), sum(not r['euler'] for r in rs)))
    for lab, sub in (('all', rs), ('U0 > 0', [r for r in rs if r['U0'] > 0]), ('tight (slack 0)', [r for r in rs if r['slack'] == 0]),
                     ('with an isolated B3', [r for r in rs if r['n3iso'] > 0])):
        L.write('  (2) payment, %s (%d): unpaid = 0 at D = %s\n' % (lab, len(sub), ', '.join('%s: %d' % (D, sum(r['pay'][D] == 0 for r in sub)) for D in DS)))
    bad = [r for r in rs if r['pay']['2'] > 0]
    L.write('      D = 2 failures by (k, U0, slack, unpaid_2, unpaid_3): %s\n' % sorted(collections.Counter((r['k'], r['U0'], r['slack'], r['pay']['2'], r['pay']['3']) for r in bad).items())[:20])
    for ver in ('full', 'game', 'blocks'):
        cm = collections.Counter((r['k'], r['g'][ver]['c'] - r['g'][ver]['mu']) for r in rs)
        L.write('  (1) %s graph: (k, c - mu) distribution %s\n' % (ver, sorted(cm.items())))
        tight = collections.Counter((r['k'], r['g'][ver]['c'], r['g'][ver]['mu']) for r in rs if r['slack'] == 0)
        L.write('      tight states (k, c, mu): %s\n' % sorted(tight.items())[:15])
        grp = collections.defaultdict(set)
        for r in rs: grp[(r['k'], r['g'][ver]['c'], r['g'][ver]['mu'])].add(r['slack'])
        L.write('      slack an exact function of (k, c, mu)? groups %d, groups with >1 slack value %d\n' % (len(grp), sum(len(v) > 1 for v in grp.values())))
        grpu = collections.defaultdict(set)
        for r in rs: grpu[(r['k'], r['g'][ver]['c'], r['g'][ver]['mu'], r['g'][ver]['X'])].add(r['U0'])
        L.write('      U0 an exact function of (k, c, mu, X)? groups %d, with >1 value %d\n' % (len(grpu), sum(len(v) > 1 for v in grpu.values())))
    fx = collections.Counter((r['k'], r['g']['full']['X'] % 2, r['g']['full']['c']) for r in rs)
    L.write('  full graph: (k, crossings mod 2, components) %s\n' % sorted(fx.items()))
L.close(); print(open(logf).read())
