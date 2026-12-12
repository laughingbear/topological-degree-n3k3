"""P389: which (sink type, grid offset) classes pay isolated B3 blocks; greedy reduction to an inclusion-minimal class set S*.
usage: python3 offs389.py STATES.json KILLWALK.json NRAND OUT.json LOG"""
import sys, os, json, collections, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p385'))
import face385 as F
W = F.W
def typed(vec, N, tix):
    fc = F.Face(vec, N, tix); A = fc.A; dem = []; snk = []
    for f in fc.blocks:
        s, t = A[f]['st']; c = A[f]['c']
        if c == 3 and not any(Q is not None for Q in A[f]['ports'].values()): dem.append((s, t))
        if c == 1: snk.append(('B1', [(s, t)], 1))
        if c == 0: snk.append(('B0', [(s, t)], 2))
    for r in range(len(fc.runs)):
        e = int(fc.c0[('R', r)] - len(fc.runs[r])); pos = [(s, s + 1) for s in fc.runs[r]]
        if e > 0: dem += [pos[0]] * e
        elif e < 0: snk.append(('R', pos, -e))
    # edges: for each demand a and sink b, the set of classes joining them (Chebyshev <= 2)
    E = []
    for p in dem:
        row = []
        for ty, ps, w in snk:
            cl = frozenset((ty, q[0] - p[0], q[1] - p[1]) for q in ps if max(abs(q[0] - p[0]), abs(q[1] - p[1])) <= 2)
            row.append(cl)
        E.append(row)
    return dict(k=fc.k, U0=fc.U0, nd=len(dem), w=[w for _, _, w in snk], E=E)
def paid(st, S, free=2):
    nd = st['nd']
    if nd == 0: return True
    copies = []                      # unit copies of sinks
    for b, w in enumerate(st['w']): copies += [b] * w
    adj = []
    for a in range(nd):
        adj.append([i for i, b in enumerate(copies) if st['E'][a][b] & S] + ['F%d' % j for j in range(free)])
    match = {}
    def aug(a, seen):
        for v in adj[a]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v], seen):
                match[v] = a; return True
        return False
    return all(aug(a, set()) for a in range(nd))
def randoms(n):
    rng = np.random.default_rng(387); out = []; TIX = {}
    while len(out) < n:
        N = int(rng.choice([12, 14, 16])); g = rng.normal(size=(N, 3))
        v = W.chi_vec_from_coords(g, TIX.setdefault(N, W.tix_of(N)))
        if v is None: continue
        out.append((v, N))
    return out
if __name__ == '__main__':
    stf, kwf, NR, outj, logf = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time(); TIX = {}
    states = []
    for r in json.load(open(stf))['kept']:
        N = r['N']; states.append(('census', typed(np.array(r['chi'], dtype=np.int8), N, TIX.setdefault(N, W.tix_of(N)))))
    wk = json.load(open(kwf)); seen = set()
    for x in wk['kills']:
        v = tuple(x['vec'])
        if v not in seen: seen.add(v); states.append(('kill', typed(np.array(x['vec'], dtype=np.int8), wk['N'], W.tix_of(wk['N']))))
    rnd = [('random', typed(v, N, TIX.setdefault(N, W.tix_of(N)))) for v, N in randoms(NR)]
    ALL = frozenset((ty, ds, dt) for ty in ('B1', 'B0', 'R') for ds in range(-2, 3) for dt in range(-2, 3))
    build = [st for src, st in states if st['nd']]
    log.write('states with a demand: census %d, kill %d; random %d (with a demand %d) (%.0fs)\n' % (sum(1 for s, st in states if s == 'census' and st['nd']),
              sum(1 for s, st in states if s == 'kill' and st['nd']), len(rnd), sum(1 for s, st in rnd if st['nd']), time.time() - t0))
    assert all(paid(st, ALL) for st in build), 'radius-2 payment fails somewhere'
    # (1) frequencies: share of isolated-B3 demands having a sink of each class
    freq = collections.Counter(); ndem = 0
    for st in build:
        for a in range(st['nd']):
            ndem += 1
            for cl in set().union(*st['E'][a]) if st['E'][a] else set(): freq[cl] += 1
    log.write('(1) demands %d; classes by share of demands having such a sink (top 30): %s\n' % (ndem,
              ', '.join('%s(%+d,%+d) %.3f' % (c[0], c[1], c[2], freq[c] / ndem) for c in sorted(freq, key=lambda c: -freq[c])[:30])))
    # (2) greedy reduction
    idx = collections.defaultdict(list)
    for i, st in enumerate(build):
        for row in st['E']:
            for cl in row:
                for c in cl: idx[c].append(i)
    for c in idx: idx[c] = sorted(set(idx[c]))
    S = set(ALL); order = sorted(ALL, key=lambda c: (freq[c], c))
    for c in order:
        S2 = frozenset(S - {c})
        if all(paid(build[i], S2) for i in idx.get(c, [])): S = set(S2)
    S = frozenset(S)
    log.write('(2) greedy S* (%d classes): %s (%.0fs)\n' % (len(S), ', '.join('%s(%+d,%+d) share %.3f' % (c[0], c[1], c[2], freq[c] / ndem) for c in sorted(S, key=lambda c: -freq[c])), time.time() - t0))
    ok_all = sum(paid(st, S) for st in build); ok_r = sum(paid(st, S) for src, st in rnd if st['nd']); nr_d = sum(1 for src, st in rnd if st['nd'])
    log.write('    re-check S* from scratch: census+kill %d/%d paid; random (not used to build S*) %d/%d paid\n' % (ok_all, len(build), ok_r, nr_d))
    ok_r_all = sum(paid(st, ALL) for src, st in rnd if st['nd'])
    log.write('    random states paid with all 75 classes: %d/%d\n' % (ok_r_all, nr_d))
    # free units actually needed under S*
    fneed = collections.Counter()
    for st in build:
        f = next(fr for fr in (0, 1, 2) if paid(st, S, fr))
        fneed[f] += 1
    log.write('    free units needed under S*: %s\n' % sorted(fneed.items()))
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, S=sorted(map(list, S)), freq={'%s,%d,%d' % c: freq[c] for c in freq}, ndem=ndem), open(outj, 'w'))
    print(open(logf).read())
