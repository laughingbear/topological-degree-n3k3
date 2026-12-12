"""P386 (4)+(5): fractional packing LP and bounded-radius transport test.
usage: python3 transport386.py STATES.json P385PARTS_GLOB OUT.json LOG PART/NPARTS"""
import sys, os, json, time, collections, glob
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
from scipy.sparse.csgraph import maximum_flow, shortest_path
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p385')); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import face385 as F
W = F.W
DS = [1, 2, 3, 4, 5, 6, 99, 'inf']
def analyse(fc, nu4):
    A = fc.A; nodes = fc.allnodes(); ni = {n: i for i, n in enumerate(nodes)}; n = len(nodes)
    adj = lil_matrix((n, n))
    for Q, (a, b) in fc.ends.items(): adj[ni[a], ni[b]] = 1; adj[ni[b], ni[a]] = 1
    dist = shortest_path(adj.tocsr(), unweighted=True)
    sinks = []; dem = []
    for nd in nodes:
        if nd[0] == 'B':
            c = A[nd[1]]['c']
            if c == 1: sinks.append((ni[nd], 1))
            elif c == 0: sinks.append((ni[nd], 2))
            elif c == 3: dem.append(ni[nd])
        else:
            e = int(fc.c0[nd] - len(fc.runs[nd[1]]))
            if e < 0: sinks.append((ni[nd], -e))
            elif e > 0: dem += [ni[nd]] * e
    res = {}
    for D in DS:
        # flow network: source 0, sinks 1..S, demands S+1.., free unit node, sink node
        S = len(sinks); T = len(dem); FREE = 1 + S + T; SINK = FREE + 1; N = SINK + 1
        G = lil_matrix((N, N), dtype=np.int32)
        for i, (nd, w) in enumerate(sinks): G[0, 1 + i] = w
        G[0, FREE] = 1
        for j, d in enumerate(dem):
            G[1 + S + j, SINK] = 1; G[FREE, 1 + S + j] = 1
            for i, (nd, w) in enumerate(sinks):
                if D == 'inf' or dist[nd, d] <= D: G[1 + i, 1 + S + j] = w
        fl = maximum_flow(csr_matrix(G), 0, SINK).flow_value if T else 0
        res[D] = int(T - fl)
    # fractional packing of <= 4-facet structures with saving >= 2
    structs = [s for s in fc.structures(4) if s[1] <= -2]
    frac = 0.0
    if structs:
        fn = sorted({m for s in structs for m in s[2]}); fi = {m: i for i, m in enumerate(fn)}
        M = lil_matrix((len(fn), len(structs)))
        for j, s in enumerate(structs):
            for m in s[2]: M[fi[m], j] = 1
        r = linprog(-np.ones(len(structs)), A_ub=M.tocsr(), b_ub=np.ones(len(fn)), bounds=(0, 1), method='highs')
        assert r.status == 0; frac = float(-r.fun)
    return dict(unpaid=res, n3=len([d for d in dem]), nsinks=len(sinks), frac4=frac, nu4=nu4, nstruct=len(structs))
if __name__ == '__main__':
    st, pglob, outj, logf, part = sys.argv[1:6]; a, b = map(int, part.split('/'))
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); log.flush()
    nu = {}
    for p in sorted(glob.glob(pglob)):
        for r in json.load(open(p))['rows']: nu[(r['set'], r['src'], r['idx'])] = r['nu2_m']['4']
    rows = json.load(open(st))['kept']; res = []; tal = collections.Counter(); t0 = time.time(); TIX = {}
    for j, row in enumerate(rows):
        if j % b != a: continue
        N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
        fc = F.Face(np.array(row['chi'], dtype=np.int8), N, tix)
        nu4 = nu.get((row['set'], row['src'], row['idx']))
        r = analyse(fc, nu4); r.update(set=row['set'], src=row['src'], idx=row['idx'], N=N, U0=int(fc.U0), k=fc.k); res.append(r)
        tal['states'] += 1; tal['nu4 known'] += nu4 is not None
        if nu4 is not None:
            for D in DS: tal['unpaid_%s <= 2 nu4' % D] += r['unpaid'][D] <= 2 * nu4
            tal['unpaid_inf == max(U0,0)'] += (r['unpaid']['inf'] == max(int(fc.U0), 0))
            if fc.U0 > 0:
                tal['U0>0'] += 1
                for D in DS: tal['U0>0: unpaid_%s <= 2 nu4' % D] += r['unpaid'][D] <= 2 * nu4
                tal['U0>0: frac4 >= U0/2'] += r['frac4'] >= fc.U0 / 2 - 1e-9
                tal['U0>0: frac4 - nu4 >= 0.5'] += r['frac4'] - nu4 >= 0.5 - 1e-9
                tal['U0>0: frac4 == nu4'] += abs(r['frac4'] - nu4) < 1e-9
        if len(res) % 1000 == 0: log.write('%d states %.0fs\n' % (len(res), time.time() - t0)); log.flush()
    log.write(json.dumps(dict(sorted(tal.items()))) + '\n'); log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w')); print(dict(tal), '%.0fs' % (time.time() - t0))
