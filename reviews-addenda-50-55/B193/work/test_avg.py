# B193: Theorem D averaged over all subsets (P692 sec 4), pair heredity, and sum_s I_s/s <= M.
import sys, random, time
from fractions import Fraction as Fr
from itertools import combinations
from geo import *
from analyse import analyse
from test12 import rand_shape, rand_map, rand_u, trig_map, best_trig

def Dval(R):
    return Fr(R['Ak'][0][1]) + Fr(R['q'], 2)

def run(cfg, Cm, u):
    V = cfg.n
    data = {}
    for s in range(5, V+1):
        for Q in combinations(range(V), s):
            sub = Config([cfg.pts[i] for i in Q]); subm = Map([Cm.C[i] for i in Q])
            if s == 5:
                Kq = sub.facets(range(5)); A1 = 0; qq = 0
                for f, o in Kq.items():
                    sgn_ = o*subm.phi(f); qq += sgn_ < 0
                    if coeff_signs(subm, f, u).count(-1) == 1: A1 += sgn_
                data[Q] = dict(D=Fr(A1) + Fr(qq, 2), even=0, I=0, pairs=set(), M=0, E=10, Edges=set(combinations(Q, 2)))
                assert data[Q]['D'] >= 0
                continue
            R = analyse(sub, subm, [u], checkW=False)
            pairs = set()
            even = 0
            for (v, T, L, sT, a, c) in R['pairs']:
                key = (Q[v], tuple(Q[i] for i in T))
                pairs.add(key)
                if sum(1 for x in L.values() if x > 0) % 2 == 0: even += 1
            data[Q] = dict(D=Dval(R), even=even, I=R['I'], pairs=pairs, M=R['M'], E=R['E'], Edges=set((Q[a], Q[b]) for (a, b) in __import__('geo').edges_of(R['K'])))
    # per-Q Theorem D, s >= 6
    for Q, r in data.items():
        s = len(Q)
        if s >= 6:
            avg = sum(data[tuple(x for x in Q if x != v)]['D'] for v in Q)/s
            assert r['D'] - avg == Fr(r['even'] + s - r['I'], 2*s), ('Theorem D', Q)
    # pair heredity: pair of Q stays a pair of Q - x for x outside its 5 corners
    nher = 0
    for Q, r in data.items():
        for (v, T) in r['pairs']:
            for x in Q:
                if x == v or x in T or len(Q) <= 6: continue
                Q2 = tuple(y for y in Q if y != x)
                assert (v, T) in data[Q2]['pairs'], ('heredity', Q, v, T, x); nher += 1
    # edges of P stay edges of every subset; non-edges stay non-edges upward
    for Q, r in data.items():
        for e in combinations(Q, 2):
            if e in data[tuple(range(V))]['Edges']: assert e in r['Edges']
    # averages
    Ds = {}; evs = {}; Is = {}
    for s in range(5, V+1):
        Qs = [Q for Q in data if len(Q) == s]
        Ds[s] = sum(data[Q]['D'] for Q in Qs)/len(Qs)
        evs[s] = Fr(sum(data[Q]['even'] for Q in Qs), len(Qs))
        Is[s] = Fr(sum(data[Q]['I'] for Q in Qs), len(Qs))
    for s in range(6, V+1):
        assert Ds[s] - Ds[s-1] == (evs[s] + s - Is[s])/(2*s), ('averaged D', s)
    sumI = sum(Is[s]/s for s in range(6, V+1))
    M = data[tuple(range(V))]['M']
    assert sumI <= M, ('sum I_s/s > M', sumI, M)
    lhs = sum(evs[s]/s for s in range(6, V+1))
    assert lhs == 2*(Ds[V] - Ds[5]) - (V - 5) + sumI
    # monotonicity of even pairs: even_s / (s)_5 nonincreasing in s
    ff = lambda s: s*(s-1)*(s-2)*(s-3)*(s-4)
    mono = all(evs[s]/ff(s) <= evs[s-1]/ff(s-1) for s in range(7, V+1))
    return dict(M=M, sumI=sumI, nher=nher, mono=mono, D=Ds[V], evs={s: float(evs[s]) for s in evs})

if __name__ == '__main__':
    seed = int(sys.argv[1]); n = int(sys.argv[2]); Vmin, Vmax = int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed); t0 = time.time()
    kinds = ['sphere', 'cube', 'pertcyc', 'cyclic']
    for k in range(n):
        cfg = rand_shape(rng, rng.randint(Vmin, Vmax), kinds[k % 4])
        Cm = rand_map(rng, cfg.n) if k % 2 == 0 else best_trig(rng, cfg, 20)
        u = rand_u(rng, Cm)
        r = run(cfg, Cm, u)
        print(k, kinds[k % 4], 'V', cfg.n, 'M', r['M'], 'sum I_s/s', r['sumI'], 'heredity checks', r['nher'], 'even_s/(s)_5 nonincr', r['mono'], 'D', r['D'], 'time %.1f' % (time.time()-t0), flush=True)
