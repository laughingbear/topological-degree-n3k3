"""P410 summary of the edge-rule runs (logged).  usage: python p410/sum410.py   (cwd work/)"""
import json, glob, collections
L = open('p410/out/sum410.log', 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p410/sum410.py   (cwd work/)')
allr = []
for tag in ('thmC', 'rand3', 'game', 's911', 'p408_k4', 'p408_k5', 'p408_k6'):
    try: R = json.load(open('p410/out/edge410_%s.json' % tag))
    except FileNotFoundError: log('%s: no json yet (still running)' % tag); continue
    allr += [(tag, r) for r in R]
    opt = [r for r in R if r['status'] == 0]; non = [r for r in R if r['status'] != 0]
    log('%s: %d paths, %d optimal, %d NOT optimal (time limit: no bound recorded) | control c1 violations total %d'
        % (tag, len(R), len(opt), len(non), sum(r['c1_bad'] for r in R)))
    if tag == 'thmC': log('   Theorem C: ' + ', '.join('k %d: Phi_edge %s (k^2 %d)' % (r['k'], r['phi_edge'], r['k'] ** 2) for r in R))
    if tag == 'rand3': log('   random k = 3: max Phi_edge %d over %d (Theorem 29.6: <= 9)' % (max(r['phi_edge'] for r in opt), len(opt)))
    if tag in ('game', 's911'):
        for r in R: log('   %s: k %d U %d | Phi_edge %s %s (k^2 %d)' % (r['name'], r['k'], r['U'], r['phi_edge'], 'optimal' if r['status'] == 0 else 'NOT optimal', r['k'] ** 2))
    if tag.startswith('p408'):
        k = opt[0]['k']; K2 = k * k
        log('   k %d: Phi_edge > k^2 on %d; max Phi_edge - k^2 = %d; Phi_edge - Phi_true: %s'
            % (k, sum(r['phi_edge'] > K2 for r in opt), max(r['phi_edge'] - K2 for r in opt), sorted(collections.Counter(r['phi_edge'] - r['phi_true'] for r in opt).items())))
log('TOTAL optimal test paths with U > k^2 and Phi_edge > k^2: %d' % sum(1 for t, r in allr if t not in ('thmC', 'rand3') and r['status'] == 0 and r['U'] > r['k'] ** 2 and r['phi_edge'] > r['k'] ** 2))
