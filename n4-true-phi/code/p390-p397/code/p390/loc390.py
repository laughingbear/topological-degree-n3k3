"""P390: where isolated B3 blocks sit (hex / row 1 / corner B(1,k) / column k / other boundary), who pays them by location under the
robust P389 rule (all R + all B1 classes, radius 2, f_min free units), and a row-1 version of (L_iso).
usage: python3 loc390.py STATES.json KILLWALK.json NRAND OUT.json LOG"""
import sys, os, json, collections, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p389'))
import offs389 as O
F = O.F; W = O.W
ALL = frozenset((ty, ds, dt) for ty in ('B1', 'B0', 'R') for ds in range(-2, 3) for dt in range(-2, 3))
RB1 = frozenset(c for c in ALL if c[0] in ('R', 'B1'))
def loc_of(fa, s, t, k):
    if not fa['ports']: return 'hex'
    if s == 1 and t == k: return 'corner'
    if s == 1: return 'row1'
    if t == k: return 'colk'
    return 'other'
def analyse(vec, N, tix):
    fc = F.Face(vec, N, tix); A = fc.A; k = fc.k; dem = []; snk = []
    n = collections.Counter(); n3iso_r1 = 0
    for f in fc.blocks:
        s, t = A[f]['st']; c = A[f]['c']; n[c] += 1
        if c == 3 and not any(Q is not None for Q in A[f]['ports'].values()):
            L = loc_of(A[f], s, t, k); dem.append(((s, t), L)); n3iso_r1 += L in ('row1', 'corner')
        if c == 1: snk.append(('B1', [(s, t)], 1))
        if c == 0: snk.append(('B0', [(s, t)], 2))
    sum_e = 0
    for r in range(len(fc.runs)):
        e = int(fc.c0[('R', r)] - len(fc.runs[r])); pos = [(s, s + 1) for s in fc.runs[r]]; sum_e += e
        if e > 0: dem += [(pos[0], 'run')] * e
        elif e < 0: snk.append(('R', pos, -e))
    rhs = n[1] + 2 * n[0] - sum_e + 2; n3iso = sum(1 for _, L in dem if L != 'run')
    E = [[frozenset((ty, q[0] - p[0], q[1] - p[1]) for q in ps if max(abs(q[0] - p[0]), abs(q[1] - p[1])) <= 2) for ty, ps, w in snk] for p, _ in dem]
    st = dict(k=k, nd=len(dem), w=[w for _, _, w in snk], E=E)
    return fc, st, dem, snk, dict(k=k, U0=fc.U0, n3iso=n3iso, n3iso_r1=n3iso_r1, slack=rhs - n3iso, slack_r1=rhs - n3iso_r1)
def assign(st, snk, S, free):
    """Kuhn matching; returns per demand the sink type used ('free' for a free unit) or None if unpaid."""
    copies = []
    for b, w in enumerate(st['w']): copies += [b] * w
    adj = [[i for i, b in enumerate(copies) if st['E'][a][b] & S] + ['F%d' % j for j in range(free)] for a in range(st['nd'])]
    match = {}
    def aug(a, seen):
        for v in adj[a]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v], seen):
                match[v] = a; return True
        return False
    for a in range(st['nd']): aug(a, set())
    out = [None] * st['nd']
    for v, a in match.items(): out[a] = 'free' if isinstance(v, str) else snk[copies[v]][0]
    return out
if __name__ == '__main__':
    stf, kwf, NR, outj, logf = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time(); TIX = {}
    src = []
    for r in json.load(open(stf))['kept']: src.append(('census', np.array(r['chi'], dtype=np.int8), r['N']))
    wk = json.load(open(kwf)); seen = set()
    for x in wk['kills']:
        v = tuple(x['vec'])
        if v not in seen: seen.add(v); src.append(('kill', np.array(x['vec'], dtype=np.int8), wk['N']))
    for v, N in O.randoms(NR): src.append(('random', v, N))
    locs = collections.Counter(); pay = collections.Counter(); unpaid = collections.Counter(); sl = collections.Counter(); rows = []
    sl_tight = collections.Counter(); locs_k = collections.Counter()
    for g, v, N in src:
        fc, st, dem, snk, info = analyse(v, N, TIX.setdefault(N, W.tix_of(N)))
        for _, L in dem: locs[(g, L)] += 1; locs_k[(g, info['k'], L)] += 1
        if st['nd']:
            fmin = next(fr for fr in (0, 1, 2) if O.paid(st, ALL, fr))
            asg = assign(st, snk, RB1, fmin)
            for (_, L), a in zip(dem, asg):
                if a is None: unpaid[(g, L)] += 1
                else: pay[(g, L, a)] += 1
        sl[(g, info['slack_r1'] - info['slack'])] += 1
        if g == 'census' and info['slack'] == 0: sl_tight[info['slack_r1']] += 1
        rows.append(dict(g=g, **info))
    log.write('(1) isolated B3 (and run demands) by location: %s\n' % sorted(locs.items()))
    log.write('    census by (k, location): %s\n' % sorted((kk[1:], c) for kk, c in locs_k.items() if kk[0] == 'census'))
    for g in ('census', 'kill', 'random'):
        tot = sum(c for (gg, L), c in locs.items() if gg == g and L != 'run')
        if tot: log.write('    %s: %s\n' % (g, ', '.join('%s %.4f' % (L, c / tot) for (gg, L), c in sorted(locs.items()) if gg == g and L != 'run')))
    log.write('(2) payer by location under all R + all B1 at f_min (sink type used): %s\n' % sorted(pay.items()))
    log.write('    unpaid (must be empty): %s\n' % sorted(unpaid.items()))
    log.write('(3) row-1 law: slack_r1 - slack (= isolated B3 off row 1 and corner) by source: %s\n' % sorted(sl.items()))
    log.write('    row-1 law slack on the census states where (L_iso) is tight: %s (states %d)\n' % (sorted(sl_tight.items()), sum(sl_tight.values())))
    log.write('    row-1 law fails (slack_r1 < 0) anywhere: %d\n' % sum(1 for r in rows if r['slack_r1'] < 0))
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, rows=rows), open(outj, 'w'))
    print(open(logf).read())
