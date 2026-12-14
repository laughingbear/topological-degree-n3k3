"""P410 FINAL summary of the edge-rule runs (logged).  usage: python p410/sum410_final.py   (cwd work/)
Adds the hour-long big-path reruns (dual upper bounds) and the late k = 6 paths to sum410.py's tables."""
import json, collections
L = open('p410/out/sum410_final.log', 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p410/sum410_final.py   (cwd work/)')
def load(tag): return json.load(open('p410/out/edge410_%s.json' % tag))
allr = []
for tag in ('thmC', 'rand3'):
    R = load(tag); allr += [(tag, r) for r in R]
    log('%s: %d paths, %d optimal | control c1 violations %d' % (tag, len(R), sum(r['status'] == 0 for r in R), sum(r['c1_bad'] for r in R)))
log('   Theorem C: ' + ', '.join('k %d: Phi_edge %s = k^2' % (r['k'], r['phi_edge']) if r['phi_edge'] == r['k']**2 else 'k %d: %s' % (r['k'], r['phi_edge']) for r in load('thmC')))
log('   random k = 3: max Phi_edge %d over %d' % (max(r['phi_edge'] for r in load('rand3')), len(load('rand3'))))
# P408 paths: merge k6 and k6_late by name (late run supersedes)
for tag, extra in (('p408_k4', None), ('p408_k5', None), ('p408_k6', 'p408_k6_late')):
    D = collections.OrderedDict((r['name'], r) for r in load(tag))
    if extra:
        for r in load(extra): D[r['name']] = r
    R = list(D.values()); allr += [(tag, r) for r in R]
    opt = [r for r in R if r['status'] == 0]; k = R[0]['k']; K2 = k * k
    log('%s: %d paths (U > k^2), %d optimal | c1 violations %d | Phi_edge > k^2 on %d | max Phi_edge - k^2 = %d | Phi_edge - Phi_true: %s'
        % (tag + ('+late' if extra else ''), len(R), len(opt), sum(r['c1_bad'] for r in R), sum(r['phi_edge'] > K2 for r in opt),
           max(r['phi_edge'] - K2 for r in opt), sorted(collections.Counter(r['phi_edge'] - r['phi_true'] for r in opt).items())))
log('game-era and s911 paths (best of the 600 s run and the 3600 s rerun):')
G = {r['name']: r for r in load('game')}
for tag in ('big_k8', 'big_k9', 'big_s911'):
    for r in load(tag): G[r['name']] = r
for r in G.values():
    K2 = r['k'] ** 2
    if r['status'] == 0:
        log('   %s: k %d U %d | Phi_edge = %d OPTIMAL | k^2 - Phi_edge = %d' % (r['name'], r['k'], r['U'], r['phi_edge'], K2 - r['phi_edge']))
    else:
        ub = r.get('ub'); allr.append(('big', r))
        log('   %s: k %d U %d | %d <= Phi_edge <= %s (time limit; dual bound) | k^2 - upper bound = %s'
            % (r['name'], r['k'], r['U'], r['phi_edge'], int(ub) if ub is not None else 'none', K2 - int(ub) if ub is not None else 'n/a'))
    allr.append(('gamecat', r))
bad = [r['name'] for t, r in allr if t == 'gamecat' and (r['phi_edge'] > r['k']**2 if r['status'] == 0 else (r.get('ub') is None or r['ub'] > r['k']**2))]
log('Paths where the edge rule does NOT certify Phi <= k^2: %s' % (bad if bad else 'none'))
log('TOTAL optimal test paths with Phi_edge > k^2: %d' % sum(1 for t, r in allr if t != 'gamecat' and r['status'] == 0 and r['phi_edge'] > r['k'] ** 2))
