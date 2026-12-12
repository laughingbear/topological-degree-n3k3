"""P388 (2b, 2c): strength of the grid-distance payment.  For every state with a demand: is D = 2 a real restriction (some demand-sink
pair at Chebyshev distance > 2)? unpaid with free units (2) and without (0), at D = 1, 2, unbounded.
usage: python3 dist388.py STATES.json OUT.json LOG [KILLWALK.json]"""
import sys, os, json, collections, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import ncg388 as G
F = G.F; W = G.W
def dem_snk(vec, N, tix):
    fc = F.Face(vec, N, tix); A = fc.A; iso = []; snk = []
    for f in fc.blocks:
        s, t = A[f]['st']; c = A[f]['c']
        if c == 3 and not any(Q is not None for Q in A[f]['ports'].values()): iso.append(((s, t), 1))
        if c == 1: snk.append(([(s, t)], 1))
        if c == 0: snk.append(([(s, t)], 2))
    dem = list(iso)
    for r in range(len(fc.runs)):
        e = int(fc.c0[('R', r)] - len(fc.runs[r])); pos = [(s, s + 1) for s in fc.runs[r]]
        if e > 0: dem += [(pos[0], 1)] * e
        elif e < 0: snk.append((pos, -e))
    return fc.k, fc.U0, dem, snk
def dmax(dem, snk):
    return max((min(max(abs(p[0] - q[0]), abs(p[1] - q[1])) for q in ps) for p, _ in dem for ps, _ in snk), default=0)
if __name__ == '__main__':
    stf, outj, logf = sys.argv[1:4]; kwf = sys.argv[4] if len(sys.argv) > 4 else None
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time()
    items = [('census', np.array(r['chi'], dtype=np.int8), r['N']) for r in json.load(open(stf))['kept']]
    if kwf:
        wk = json.load(open(kwf)); seen = set()
        for x in wk['kills']:
            v = tuple(x['vec'])
            if v not in seen: seen.add(v); items.append(('kill', np.array(x['vec'], dtype=np.int8), wk['N']))
    res = []; TIX = {}
    for src, vec, N in items:
        k, U0, dem, snk = dem_snk(vec, N, TIX.setdefault(N, W.tix_of(N)))
        if not dem: continue
        p2 = G.payment(dem, snk, 2); p0 = G.payment(dem, snk, 0)
        res.append(dict(src=src, k=k, U0=U0, ndem=len(dem), dmax=dmax(dem, snk), pay2={str(d): int(u) for d, u in p2.items()}, pay0={str(d): int(u) for d, u in p0.items()}))
    for src in ('census', 'kill'):
        rs = [r for r in res if r['src'] == src]
        for k in sorted({r['k'] for r in rs}):
            rk = [r for r in rs if r['k'] == k]; real = [r for r in rk if r['dmax'] > 2]
            log.write('%s k=%d: states with a demand %d; D=2 a real restriction on %d, of which unpaid_2 = 0 on %d; with D=2 real and U0 > 0: %d (ok %d)\n' % (src, k,
                      len(rk), len(real), sum(r['pay2']['2'] == 0 for r in real), sum(r['U0'] > 0 for r in real), sum(r['U0'] > 0 and r['pay2']['2'] == 0 for r in real)))
            log.write('      free units needed (no-free unpaid) at D=1 / D=2 / unbounded: %s / %s / %s\n' % (sorted(collections.Counter(r['pay0']['1'] for r in rk).items()),
                      sorted(collections.Counter(r['pay0']['2'] for r in rk).items()), sorted(collections.Counter(r['pay0']['99'] for r in rk).items())))
            log.write('      cost of the distance limit (no free units): unpaid_2 - unpaid_inf > 0 on %d states\n' % sum(r['pay0']['2'] > r['pay0']['99'] for r in rk))
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w')); print(open(logf).read())
