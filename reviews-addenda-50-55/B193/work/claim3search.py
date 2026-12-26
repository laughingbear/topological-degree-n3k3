# B193: hill-climb on real vectors at real degree-8 edges with both ends joined to all corners:
# can the 8 ring tetrahedra be positive and all 6 fan pairs of v follow pattern (5)/(1)?  (SEARCH only)
import sys, random, time, collections
from itertools import combinations
from geo import *
from analyse import lam
from tri import shape, triangulations
from test12 import rand_shape
import claim3geo
from claim3geo import link_cycle, pattern_ok

def cost(cfg, K, ring, fan, v, C):
    Cm = Map(C)
    c = 0
    for f in ring:
        if Cm.phi(f) == 0: return None
        if K[f]*Cm.phi(f) < 0: c += 1
    for T in fan:
        S = T + (v,)
        for i in S:
            if Cm.phi(tuple(sorted(x for x in S if x != i))) == 0: return None
        L = {i: lam(cfg, Cm, S, i) for i in S}
        if not pattern_ok(L, v): c += 1
    return c

def search(rng, cfg, K, Kv, v, u, steps):
    V = cfg.n
    cyc, ring = link_cycle(K, v, u)
    fan = [T for T in Kv if T not in K and u in T]
    pos = {x: i for i, x in enumerate(cyc)}
    tr = frozenset(tuple(sorted(pos[x] for x in T if x != u)) for T in fan)
    cls = shape(tr, len(cyc))
    C = [tuple(rng.randint(-100, 100) for _ in range(4)) for _ in range(V)]
    cur = cost(cfg, K, ring, fan, v, C)
    while cur is None:
        C = [tuple(rng.randint(-100, 100) for _ in range(4)) for _ in range(V)]; cur = cost(cfg, K, ring, fan, v, C)
    best = cur
    rel = [v, u] + cyc
    for s in range(steps):
        i = rng.choice(rel); old = C[i]
        C[i] = tuple(x + rng.randint(-40, 40) for x in old) if rng.random() < 0.7 else tuple(rng.randint(-100, 100) for _ in range(4))
        c = cost(cfg, K, ring, fan, v, C)
        if c is not None and (c <= cur or rng.random() < 0.05):
            cur = c; best = min(best, c)
            if c == 0: return cls, 0, list(C)
        else: C[i] = old
    return cls, best, None

if __name__ == '__main__':
    seed = int(sys.argv[1]); nsh = int(sys.argv[2]); steps = int(sys.argv[3])
    rng = random.Random(seed); t0 = time.time()
    res = collections.defaultdict(list); done = collections.Counter()
    for s in range(nsh):
        cfg = rand_shape(rng, rng.randint(10, 15), ['pertcyc', 'sphere', 'cyclic', 'cube'][s % 4])
        V = cfg.n; K = cfg.facets(range(V)); Ed = edges_of(K)
        deg = collections.Counter(x for e in Ed for x in e)
        cand = [(v, u) for (v, u) in Ed if deg[v] == V-1 and deg[u] == V-1 and Ed[(v, u)] == 8]
        for (v, u) in cand:
            for (a, b) in ((v, u), (u, v)):
                Kv = cfg.facets([y for y in range(V) if y != a])
                cyc, ring = link_cycle(K, a, b)
                fan = [T for T in Kv if T not in K and b in T]
                pos = {x: i for i, x in enumerate(cyc)}
                cls = shape(frozenset(tuple(sorted(pos[x] for x in T if x != b)) for T in fan), 8)
                if done[cls] >= 6: continue
                done[cls] += 1
                cls, best, C = search(rng, cfg, K, Kv, a, b, steps)
                res[cls].append(best)
                if C is not None:
                    # re-verify exactly from scratch
                    Cm = Map(C)
                    assert all(K[f]*Cm.phi(f) > 0 for f in ring)
                    assert all(pattern_ok({i: lam(cfg, Cm, T+(a,), i) for i in T+(a,)}, a) for T in fan)
                    print('FOUND ring+fan at class', cls, 'shape points', cfg.pts, 'edge', a, b, 'vectors', C, flush=True)
    for cls, b in sorted(res.items()): print(cls, 'best costs', b)
    print('time %.1f' % (time.time()-t0))
