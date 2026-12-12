"""P388 (1)-(2): non-crossing graph of gamma-edges vs (-gamma)-edges, and grid-distance payment for isolated B3 blocks.
e_i = g_i g_{i+1}, f_j = -g_j -g_{j+1}, i, j = 0..N-2; X[i][j] = [e_i crosses f_j] = rlib10.crossing({i,i+1,j,j+1}) for |i-j| >= 2, else 0.
G_D(version): bipartite graph on the e's and f's of the version, one edge per NON-crossing pair.  Versions: full (all pairs),
game (pairs in blocks and windows: rows e_{2s-2}, e_{2s-1}, columns f_{2t-1}, f_{2t}, t >= s+1), blocks (t >= s+2).
Grid payment: demands = isolated B3 (1 each) and runs with e_R > 0 (e_R); sinks = B1 (1), B0 (2), runs with e_R < 0 (-e_R), positions
(s,t) for blocks and (s, s+1) for the windows of a run; a sink pays a demand within Chebyshev distance <= D; 2 free units pay anything.
usage: python3 ncg388.py STATES.json OUT.json LOG PART/NPARTS [KILLWALK.json]"""
import sys, os, json, collections, time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p385'))
import face385 as F
W = F.W; L = W.L
DS = [0, 1, 2, 3, 4, 99]
def graph_stats(pairs, X):
    """pairs: list of (i, j); returns V, E, c, mu of the non-crossing bipartite graph on the vertices touched by pairs"""
    verts = {('e', i) for i, j in pairs} | {('f', j) for i, j in pairs}
    par = {v: v for v in verts}
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    E = 0
    for i, j in pairs:
        if not X[i][j]:
            E += 1; a, b = find(('e', i)), find(('f', j))
            if a != b: par[a] = b
    c = len({find(v) for v in verts}); V = len(verts)
    return dict(V=V, E=E, c=c, mu=E - V + c, X=len(pairs) - E)
def payment(dem, snk, free=2):
    """dem: list of ((s,t), w); snk: list of (list of positions, w); returns {D: unpaid}"""
    out = {}
    tot = sum(w for _, w in dem)
    if tot == 0: return {D: 0 for D in DS}
    for D in DS:
        nd, ns = len(dem), len(snk); S = 0; T = 1 + nd + ns + 1; FR = 1 + nd + ns
        rows, cols, caps = [], [], []
        def add(a, b, c): rows.append(a); cols.append(b); caps.append(c)
        for a, (p, w) in enumerate(dem):
            add(S, 1 + a, w); add(1 + a, FR, w)
            for b, (ps, ws) in enumerate(snk):
                if min(max(abs(p[0] - q[0]), abs(p[1] - q[1])) for q in ps) <= D: add(1 + a, 1 + nd + b, w)
        for b, (ps, ws) in enumerate(snk): add(1 + nd + b, T, ws)
        add(FR, T, free)
        M = csr_matrix((np.array(caps, dtype=np.int32), (rows, cols)), shape=(T + 1, T + 1))
        out[D] = tot - maximum_flow(M, S, T).flow_value
    return out
def analyse(vec, N, tix):
    fc = F.Face(vec, N, tix); k = fc.k; A = fc.A; chi = fc.g and W.FastChi(N, vec, tix)
    X = [[0] * (N - 1) for _ in range(N - 1)]
    for i in range(N - 1):
        for j in range(N - 1):
            if abs(i - j) >= 2: X[i][j] = 1 if L.crossing(chi, [i, i + 1, j, j + 1]) else 0
    blk = [(i, j) for s in range(1, k + 1) for t in range(s + 2, k + 1) for i in (2 * s - 2, 2 * s - 1) for j in (2 * t - 1, 2 * t)]
    win = [(i, j) for s in range(1, k) for t in (s + 1,) for i in (2 * s - 2, 2 * s - 1) for j in (2 * t - 1, 2 * t)]
    full = [(i, j) for i in range(N - 1) for j in range(N - 1)]
    g = dict(full=graph_stats(full, X), game=graph_stats(blk + win, X), blocks=graph_stats(blk, X))
    n = collections.Counter(); iso = []; s1 = []; s0 = []; cmis = 0
    for f in fc.blocks:
        s, t = A[f]['st']; c = A[f]['c']; n[c] += 1
        cx = sum(X[i][j] for i in (2 * s - 2, 2 * s - 1) for j in (2 * t - 1, 2 * t)); cmis += (cx != c)
        if c == 3 and not any(Q is not None for Q in A[f]['ports'].values()): iso.append(((s, t), 1))
        if c == 1: s1.append(([(s, t)], 1))
        if c == 0: s0.append(([(s, t)], 2))
    eR = [fc.c0[('R', r)] - len(fc.runs[r]) for r in range(len(fc.runs))]
    assert all(e == int(e) for e in eR); eR = [int(e) for e in eR]
    dem = list(iso); snk = s1 + s0
    for r, e in enumerate(eR):
        pos = [(s, s + 1) for s in fc.runs[r]]
        if e > 0:
            for _ in range(e): dem.append((pos[0], 1))
        elif e < 0: snk.append((pos, -e))
    b = len(iso) - n[1] - 2 * n[0]; slack = 2 - sum(eR) - b
    return dict(k=k, U0=fc.U0, slack=int(slack), n3iso=len(iso), n=dict(n), sumeR=int(sum(eR)), cmis=cmis, g=g,
                pay={str(D): int(u) for D, u in payment(dem, snk).items()},
                euler=(sum(c - 2 for c in [A[f]['c'] for f in fc.blocks]) == 2 * len(fc.blocks) - g['blocks']['V'] + g['blocks']['c'] - g['blocks']['mu']))
if __name__ == '__main__':
    stf, outj, logf, part = sys.argv[1:5]; kwf = sys.argv[5] if len(sys.argv) > 5 else None
    a, bb = map(int, part.split('/'))
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time()
    res = []; TIX = {}
    for idx, row in enumerate(json.load(open(stf))['kept']):
        if idx % bb != a: continue
        N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
        r = analyse(np.array(row['chi'], dtype=np.int8), N, tix); r.update(src='census', idx=idx); res.append(r)
    if kwf and a == 0:
        wk = json.load(open(kwf)); seen = set()
        for x in wk['kills']:
            v = tuple(x['vec'])
            if v in seen: continue
            seen.add(v); r = analyse(np.array(x['vec'], dtype=np.int8), wk['N'], W.tix_of(wk['N'])); r.update(src='kill', idx=None); res.append(r)
    log.write('rows %d; block crossing mismatches vs face385: %d; Euler identity fails: %d; elapsed %.0f s\n' % (len(res),
              sum(r['cmis'] for r in res), sum(not r['euler'] for r in res), time.time() - t0))
    log.close(); json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w')); print(open(logf).read())
