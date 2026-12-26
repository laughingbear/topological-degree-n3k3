# B193 claim 3 on real exact shapes: forced fan, chi signs, side-sign identities, counting identity.
import sys, random, time, collections
from itertools import combinations
from geo import *
from analyse import lam
from tri import shape, triangulations, counting_test
from test12 import rand_shape, rand_map

def link_cycle(K, v, u):
    fs = [f for f in K if v in f and u in f]
    adj = collections.defaultdict(list)
    for f in fs:
        a, b = [x for x in f if x not in (v, u)]
        adj[a].append(b); adj[b].append(a)
    assert all(len(x) == 2 for x in adj.values())
    start = min(adj); cyc = [start]; prev = None; cur = start
    while True:
        nx = [y for y in adj[cur] if y != prev][0] if prev is not None else adj[cur][0]
        if nx == start: break
        cyc.append(nx); prev, cur = cur, nx
    assert len(cyc) == len(fs)
    return cyc, fs

def pattern_ok(L, v):
    pos = [i for i, s in L.items() if s > 0]
    if len(pos) == 5: return 5
    if len(pos) == 1 and pos[0] != v: return 1
    return 0

def study_edge(cfg, K, Kv_cache, v, u, maps, stats):
    V = cfg.n
    cyc, ring = link_cycle(K, v, u); k = len(cyc)
    pos = {x: i for i, x in enumerate(cyc)}
    # orientation of the cycle: chi(v,u,x,y,z) for cyclically increasing triples must be constant
    vals = set()
    for (i, j, l) in combinations(range(k), 3):
        vals.add(cfg.chi((v, u, cyc[i], cyc[j], cyc[l])))
    assert len(vals) == 1, 'chi(v,u,x,y,z) not constant on cyclic triples'
    if vals.pop() < 0: cyc = cyc[::-1]; pos = {x: i for i, x in enumerate(cyc)}
    res = {}
    for (a, b) in ((v, u), (u, v)):
        Ka = Kv_cache[a]
        fan = [T for T in Ka if T not in K and b in T]
        assert len(fan) == k - 2, ('fan size', len(fan), k)
        tris = []
        for T in fan:
            t = [x for x in T if x != b]
            assert all(x in pos for x in t), 'fan triangle uses non-link corner'
            tris.append(tuple(sorted(pos[x] for x in t)))
        trset = frozenset(tris)
        assert trset in TRI[k], 'fan is not a triangulation of the link polygon'
        res[a] = (fan, trset)
    stats['edges'][k] += 1
    stats['shapes'][(k, shape(res[v][1], k))] += 1
    ringsign = {}
    for Cm in maps:
        for f in ring:
            x, y = [cyc_idx for cyc_idx in f if cyc_idx not in (v, u)]
            ringsign[frozenset((pos[x], pos[y]))] = K[f]*Cm.phi(f)
        for (a, b) in ((v, u), (u, v)):
            fan, trset = res[a]
            negsides = 0; sidelam = {}
            for T in fan:
                S = T + (a,)
                L = {i: lam(cfg, Cm, S, i) for i in S}
                t = sorted((pos[x] for x in T if x != b))
                X, Y, Z = t
                for (p_, q_, opp) in ((X, Y, Z), (Y, Z, X), (Z, X, Y)):
                    lx = L[cyc[opp]]
                    # B192 step 2: lambda_opp = [p q] = phi(a, b, p, q) up to one global constant
                    kap = lx*Cm.phis((a, b, cyc[p_], cyc[q_]))
                    stats['kappa'][(a == v, kap)] += 1
                    sidelam[(p_, q_)] = lx
                    if lx < 0: negsides += 1
                    if (q_ - p_) % k == 1:
                        assert lx == ringsign[frozenset((p_, q_))], 'border side != ring sign'
            for (p_, q_), s in sidelam.items():
                if (q_ - p_) % k != 1:
                    assert sidelam[(q_, p_)] == -s, 'diagonal not opposite'
            nneg_ring = sum(1 for s in ringsign.values() if s < 0)
            assert negsides == nneg_ring + (k - 3), 'counting identity'
            stats['ok'] += 1

TRI = {}
if __name__ == '__main__':
    seed = int(sys.argv[1]); nsh = int(sys.argv[2]); kinds = sys.argv[3].split(','); nmin, nmax = int(sys.argv[4]), int(sys.argv[5])
    for k in range(3, 16):
        TRI[k] = set(frozenset(t) for t in triangulations(list(range(k)))) if k <= 12 else None
    rng = random.Random(seed); t0 = time.time()
    stats = dict(edges=collections.Counter(), shapes=collections.Counter(), kappa=collections.Counter(), ok=0)
    nedge = 0
    for s in range(nsh):
        cfg = rand_shape(rng, rng.randint(nmin, nmax), kinds[s % len(kinds)])
        V = cfg.n; K = cfg.facets(range(V)); Ed = edges_of(K)
        deg = collections.Counter(x for e in Ed for x in e)
        full = [x for x in range(V) if deg[x] == V - 1]
        cand = [(v, u) for (v, u) in Ed if v in full and u in full and Ed[(v, u)] <= 12]
        if not cand: continue
        Kv = {x: cfg.facets([y for y in range(V) if y != x]) for x in full}
        maps = [rand_map(rng, V) for _ in range(3)]
        for (v, u) in cand:
            study_edge(cfg, K, Kv, v, u, maps, stats); nedge += 1
    print('edges with both ends joined to all corners studied:', nedge, 'time %.1f' % (time.time()-t0))
    print('by degree k:', dict(sorted(stats['edges'].items())))
    print('kappa (side sign constant):', dict(stats['kappa']))
    print('fan shapes seen (k, shape): count')
    for key, c in sorted(stats['shapes'].items()): print('  ', key, c)
    print('map-fan checks passed:', stats['ok'])
