"""P413 summary (logged).  usage: python p413/sum413.py   (cwd work/)"""
import json, collections
L = open('p413/out/sum413.log', 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p413/sum413.py   (cwd work/)')
R = json.load(open('p413/out/edge413_A0.json')) + json.load(open('p413/out/edge413_A1.json'))
log('Part A: %d paths; MILP optimal %d; c1 violations total %d; U-mismatch asserts: none (driver would have stopped)'
    % (len(R), sum(r['status'] == 0 for r in R), sum(r['c1_bad'] for r in R)))
opt = [r for r in R if r['status'] == 0]
over = [r for r in opt if r['phi_edge'] > r['k'] ** 2]
log('Phi_edge > k^2: %d paths %s' % (len(over), [(r['src'], r['k'], r['n']) for r in over]))
bad = [r for r in opt if r['phi_edge'] < r['phi_true']]
log('Phi_edge < Phi_true (would be a bug): %d' % len(bad))
groups = collections.OrderedDict()
for r in opt: groups.setdefault((r['src'], r['k'], r['cls']), []).append(r)
log('%-14s %4s %8s %10s %14s %12s %s' % ('group', 'n', 'max U', 'max Phi_e', 'max Phi_e-k^2', '#Phi_e=k^2', 'Phi_edge - Phi_true distribution'))
for (s, k, c), G in groups.items():
    K2 = k * k
    log('%-14s %4d %8d %10d %14d %12d %s' % ('%s k%d %s' % (s, k, c), len(G), max(r['U'] for r in G), max(r['phi_edge'] for r in G),
        max(r['phi_edge'] - K2 for r in G), sum(r['phi_edge'] == K2 for r in G),
        sorted(collections.Counter(r['phi_edge'] - r['phi_true'] for r in G).items())))
eq = [r for r in opt if r['phi_edge'] == r['k'] ** 2]
log('paths with Phi_edge = k^2: %d; their classes %s; all have U = k^2: %s; all have Phi_true = k^2: %s'
    % (len(eq), dict(collections.Counter(r['cls'] for r in eq)), all(r['U'] == r['k'] ** 2 for r in eq), all(r['phi_true'] == r['k'] ** 2 for r in eq)))
d = collections.Counter(r['phi_edge'] - r['phi_true'] for r in opt)
log('overall Phi_edge - Phi_true: %s; all even: %s; max %d' % (sorted(d.items()), all(x % 2 == 0 for x in d), max(d)))
for tag in ('B1', 'B2'):
    recs = json.load(open('p413/out/edge413_%s_records.json' % tag)); last = open('p413/out/edge413_%s.log' % tag).read().strip().splitlines()[-1]
    log('walk %s: %d records, max Phi_edge %d (k^2 16), c1 violations on records %d | %s' % (tag, len(recs), max(r['phi_edge'] for r in recs), sum(r['c1_bad'] for r in recs), last))
