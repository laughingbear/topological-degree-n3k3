"""P416 summary.  usage: python p416/sum416.py   (cwd work/)"""
import json, collections, os
L = open('p416/out/sum416.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); L.write(s + '\n')
log('# command: python p416/sum416.py   (cwd work/)')
for t in ['A1', 'A2', 'B1', 'B2']:
    s = json.load(open('p416/out/state_%s.json' % t))
    R = [json.loads(l) for l in open('p416/out/h416_%s_results.jsonl' % t)]
    kinds = collections.Counter(r.get('type', r.get('kind', '?')) for r in R)
    err = os.path.getsize('p416/out/err_%s.txt' % t)
    log('%s: steps %d, elapsed %.0f s, best %s, violation lines %d, result-line types %s, stderr bytes %d'
        % (t, s['steps'], s['elapsed'], s['best'], s['viol'], dict(kinds), err))
# k = 3 sweep: union of distinct signatures, Phi_H distribution and max by U
sig = {}
for t in ['A1', 'A2']:
    for l in open('p416/out/h416_%s_signatures.jsonl' % t):
        r = json.loads(l); sig.setdefault(r['sig'], (r['U'], r['phi_H'], r['ncells']))
byU = collections.defaultdict(list)
for U, p, nc in sig.values(): byU[U].append(p)
log('k = 3 sweep (A1 + A2): distinct crossing-table signatures %d; max Phi_H %d; signatures with Phi_H = 9: %d'
    % (len(sig), max(p for U, p, nc in sig.values()), sum(p == 9 for U, p, nc in sig.values())))
log('  by U: ' + '; '.join('U %d: n %d, max Phi_H %d' % (U, len(v), max(v)) for U, v in sorted(byU.items())))
log('  U > 9 with Phi_H = 9: %d' % sum(1 for U, p, nc in sig.values() if U > 9 and p == 9))
# B1 violations
V = [json.loads(l) for l in open('p416/out/h416_B1_results.jsonl') if 'VIOLATION' in l]
log('B1 violations: %d lines, %d distinct paths, (Phi_H, U) %s, second routine confirms %s, first %s last %s'
    % (len(V), len({json.dumps(v['g']) for v in V}), dict(collections.Counter((v['phi_H'], v['U']) for v in V)),
       dict(collections.Counter(v['second_routine_confirms'] for v in V)), V[0]['t'], V[-1]['t']))
for f in ['kill416.log', 'xref416.log']:
    log('--- ' + f); [log('  ' + x.rstrip()) for x in open('p416/out/' + f) if x.startswith(('candidate', 'control'))]
