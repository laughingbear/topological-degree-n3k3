"""P414 summary (logged).  usage: python p414/sum414.py   (cwd work/)"""
import json, collections
L = open('p414/out/sum414.log', 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p414/sum414.py   (cwd work/)')
def J(t):
    try: return json.load(open('p414/out/om414_%s.json' % t))
    except FileNotFoundError: return []
log('control c5 (tables): ' + open('p414/out/om414_tables.log').read().strip().splitlines()[-1])
log('  diagnostic (p414/c5diag414.py): the one mismatch is a thin cell missed by 2,000 samples; with 200,000 more, seen == table (10 = 10)')
for r in J('thmC35'): log('Theorem C k %d: Phi_OM %s (k^2 %d), c1p %d, edge violations %s' % (r['k'], r['phi_om'], r['k'] ** 2, r['c1p'], r['edge_viol']))
zero = [l for l in open('p414/out/om414_p413zero.log') if '| k^2' in l]
zk4 = [l for l in zero if ': k 4 ' in l]
log('zero-gap controls (k = 4): %d paths, Phi_OM = Phi_true on %d' % (len(zk4), sum(1 for l in zk4 if l.split('Phi_true ')[1].split()[0] == l.split('Phi_OM ')[1].split()[0])))
gap = J('p408k4') + J('p413gap4'); opt = [r for r in gap if r['status'] == 0]
log('k = 4 gap paths (Phi_edge > Phi_true): %d (20 P408 with U > k^2, 16 P413), optimal %d' % (len(gap), len(opt)))
closed = sum(r['phi_om'] == r['phi_true'] for r in opt); tg = sum(r['phi_edge'] - r['phi_true'] for r in opt); cg = sum(r['phi_edge'] - r['phi_om'] for r in opt)
log('  Phi_OM = Phi_true on %d of %d; Phi_OM = Phi_edge on %d; total gap %d, closed by OM %d (%.0f %%)' % (closed, len(opt), sum(r['phi_om'] == r['phi_edge'] for r in opt), tg, cg, 100.0 * cg / tg))
log('  Phi_OM - Phi_true distribution: %s' % sorted(collections.Counter(r['phi_om'] - r['phi_true'] for r in opt).items()))
log('  Phi_OM > Phi_edge on %d; Phi_OM > k^2 on %d; c1p total %d; OM optima violating the edge rule: %d'
    % (sum(r['phi_om'] > r['phi_edge'] for r in opt), sum(r['phi_om'] > r['k'] ** 2 for r in opt), sum(r['c1p'] for r in opt), sum(r['edge_viol'] for r in opt)))
D = json.load(open('p414/out/duet414_k3.json')) + json.load(open('p414/out/duet414_k4.json'))
log("Duet's t3 configurations (k = 3, 4; seed 7, n 6; %d): exact Phi_true verified on %d; Duet height-MILP == exact on %d; om414 Phi_OM == t3 Phi_OM on %d; Phi_OM == exact Phi_true on %d; Phi_edge > Phi_true on %d"
    % (len(D), sum(bool(r['verified']) for r in D), sum(r['duet_true'] == r['phi_true'] for r in D), sum(r['phi_om'] == r['om_t3'] for r in D), sum(r['phi_om'] == r['phi_true'] for r in D), sum(r['edge_t3'] > r['phi_true'] for r in D)))
for t in ('t1', 't2', 't2b'):
    log('duet %s: %s' % (t, open('p414/out/duet_%s.log' % t).read().strip().splitlines()[-1]))
log('k >= 5: no feasible point within 300 s on any instance tried (see prereg NOTE 2); not evaluated')
