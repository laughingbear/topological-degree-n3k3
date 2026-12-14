"""P411 summary (logged): count invariant combinations by type.  usage: python p411/sum411.py   (cwd work/)"""
import json, collections
L = open('p411/out/sum411.log', 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p411/sum411.py   (cwd work/)')
for tag in ('thmC', 'fails', 'p408k4', 'rand10'):
    D = json.load(open('p411/out/circ411_%s.json' % tag)); npj = 0; single = collections.Counter(); multi = []
    for name, r in D.items():
        for j, rr in r.items():
            npj += 1
            for f, cst in rr['inv']:
                if len(f) == 1: single[(list(f)[0], cst)] += 1
                else: multi.append((name, j, f, cst))
    log('%s: %d paths, %d (path, arc) cases; single-window invariants (a window sum identically constant): %s; multi-window invariants: %d %s'
        % (tag, len(D), npj, dict(single), len(multi), multi[:5]))
