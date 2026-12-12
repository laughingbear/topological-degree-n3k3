"""P389 (2'), (3): greedy class reduction under the fair criterion (no more free units than all 75 classes need on that state),
and where isolated B3 blocks sit.  usage: python3 offs389b.py STATES.json KILLWALK.json NRAND OUT.json LOG"""
import sys, os, json, collections, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import offs389 as O
F = O.F; W = O.W
if __name__ == '__main__':
    stf, kwf, NR, outj, logf = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time(); TIX = {}
    states = []; diag = collections.Counter(); diag_k = collections.Counter()
    def add(src, vec, N):
        tix = TIX.setdefault(N, W.tix_of(N)); st = O.typed(vec, N, tix)
        fc = F.Face(vec, N, tix)
        for f in fc.blocks:
            s, t = fc.A[f]['st']
            if fc.A[f]['c'] == 3 and not any(Q is not None for Q in fc.A[f]['ports'].values()):
                diag[(src, t - s)] += 1; diag_k[(src, fc.k, t - s)] += 1
        states.append((src, st))
    for r in json.load(open(stf))['kept']: add('census', np.array(r['chi'], dtype=np.int8), r['N'])
    wk = json.load(open(kwf)); seen = set()
    for x in wk['kills']:
        v = tuple(x['vec'])
        if v not in seen: seen.add(v); add('kill', np.array(x['vec'], dtype=np.int8), wk['N'])
    for v, N in O.randoms(NR): add('random', v, N)
    log.write('(3) isolated B3 by (source, t - s): %s\n' % sorted(diag.items()))
    log.write('    census by (k, t - s): %s\n' % sorted((kk[1:], v) for kk, v in diag_k.items() if kk[0] == 'census'))
    ALL = frozenset((ty, ds, dt) for ty in ('B1', 'B0', 'R') for ds in range(-2, 3) for dt in range(-2, 3))
    build = [st for src, st in states if src in ('census', 'kill') and st['nd']]
    for st in build: st['fmin'] = next(fr for fr in (0, 1, 2) if O.paid(st, ALL, fr))
    log.write('    f_min (free units needed with all 75 classes): %s\n' % sorted(collections.Counter(st['fmin'] for st in build).items()))
    freq = collections.Counter(); ndem = 0
    for st in build:
        for a in range(st['nd']):
            ndem += 1
            for cl in (set().union(*st['E'][a]) if st['E'][a] else set()): freq[cl] += 1
    idx = collections.defaultdict(set)
    for i, st in enumerate(build):
        for row in st['E']:
            for cl in row:
                for c in cl: idx[c].add(i)
    S = set(ALL)
    for c in sorted(ALL, key=lambda c: (freq[c], c)):
        S2 = frozenset(S - {c})
        if all(O.paid(build[i], S2, build[i]['fmin']) for i in sorted(idx.get(c, []))): S = set(S2)
    S = frozenset(S)
    log.write("(2') fair greedy S* (%d classes): %s (%.0fs)\n" % (len(S), ', '.join('%s(%+d,%+d) %.3f' % (c[0], c[1], c[2], freq[c] / ndem) for c in sorted(S, key=lambda c: -freq[c])), time.time() - t0))
    ok = sum(O.paid(st, S, st['fmin']) for st in build)
    rnd = [st for src, st in states if src == 'random' and st['nd']]
    for st in rnd: st['fmin'] = next(fr for fr in (0, 1, 2) if O.paid(st, ALL, fr))
    okr = sum(O.paid(st, S, st['fmin']) for st in rnd)
    log.write('    re-check: census+kill %d/%d at f_min; random (fresh) %d/%d at their f_min\n' % (ok, len(build), okr, len(rnd)))
    byty = collections.Counter(c[0] for c in S)
    log.write('    S* by sink type: %s\n' % dict(byty))
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, S=sorted(map(list, S)), diag={'%s,%d' % kk: v for kk, v in diag.items()}), open(outj, 'w'))
    print(open(logf).read())
