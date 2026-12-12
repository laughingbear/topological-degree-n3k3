"""P389 addendum 2: the held-out random state not paid by the fair S*.  usage: python3 fail389.py STATES.json KILLWALK.json NRAND LOG"""
import sys, os, json, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import offs389 as O
W = O.W
if __name__ == '__main__':
    stf, kwf, NR, logf = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); TIX = {}
    ALL = frozenset((ty, ds, dt) for ty in ('B1', 'B0', 'R') for ds in range(-2, 3) for dt in range(-2, 3))
    S9 = frozenset([('R',0,-2),('R',2,0),('R',1,0),('R',0,-1),('R',1,-2),('R',2,-1),('R',2,-2),('B1',2,0),('B1',0,-1)])
    rules = {'a: S*+R(+1,-1)': S9 | {('R',1,-1)},
             'b: all R + 2 B1': frozenset(c for c in ALL if c[0] == 'R') | {('B1',2,0),('B1',0,-1)},
             'c: all R + all B1': frozenset(c for c in ALL if c[0] in ('R','B1'))}
    def st_of(vec, N):
        tix = TIX.setdefault(N, W.tix_of(N)); return O.typed(vec, N, tix)
    groups = {'census': [], 'kill': [], 'random': []}
    for r in json.load(open(stf))['kept']: groups['census'].append(st_of(np.array(r['chi'], dtype=np.int8), r['N']))
    wk = json.load(open(kwf)); seen = set()
    for x in wk['kills']:
        v = tuple(x['vec'])
        if v not in seen: seen.add(v); groups['kill'].append(st_of(np.array(x['vec'], dtype=np.int8), wk['N']))
    rv = O.randoms(NR)
    for v, N in rv: groups['random'].append(st_of(v, N))
    for g, L in groups.items():
        L2 = [st for st in L if st['nd']]
        for st in L2: st['fmin'] = next(fr for fr in (0, 1, 2) if O.paid(st, ALL, fr))
        groups[g] = L2
    for i, st in enumerate(groups['random']):
        if not O.paid(st, S9, st['fmin']):
            log.write('failing random state #%d: k=%s, demands=%d, f_min=%d\n' % (i, st.get('k'), st['nd'], st['fmin']))
            for a in range(st['nd']):
                cls = sorted(set().union(*st['E'][a])) if st['E'][a] else []
                log.write('  demand %d %s: reachable classes %s\n' % (a, st.get('dem', [None]*st['nd'])[a] if 'dem' in st else '', cls))
            for name, S in rules.items():
                log.write('  rule %s pays at f_min: %s; free units needed: %s\n' % (name, O.paid(st, S, st['fmin']),
                          next((fr for fr in (0, 1, 2) if O.paid(st, S, fr)), '>2')))
    for name, S in rules.items():
        log.write('rule %s at f_min: %s\n' % (name, ', '.join('%s %d/%d' % (g, sum(O.paid(st, S, st['fmin']) for st in L), len(L)) for g, L in groups.items())))
    log.close(); print(open(logf).read())
