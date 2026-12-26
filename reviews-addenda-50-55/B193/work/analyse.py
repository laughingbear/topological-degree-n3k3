# B193: compute all quantities of P686 sec 4 and P692 sec 4 for one shape + map, exactly.
from itertools import combinations
from fractions import Fraction as Fr
from geo import *

def tet_sign(cfg, Cm, f, o):
    return o*Cm.phi(f)

def lam(cfg, Cm, S, i):
    """sign of the face S-i of the 4-simplex S, oriented as boundary of S."""
    f = tuple(sorted(x for x in S if x != i))
    o = cfg.chi(f+(i,))       # i is the inner point of S for this face
    return o*Cm.phi(f)

def analyse(cfg, Cm, us, checkW=True):
    V = cfg.n; Sall = list(range(V))
    K = cfg.facets(Sall)
    R = {}
    sg = {f: tet_sign(cfg, Cm, f, o) for f, o in K.items()}
    p = sum(1 for s in sg.values() if s > 0); q = len(sg) - p
    Ed = edges_of(K); E = len(Ed); F = len(K)
    assert F == E - V, (F, E, V)
    M = V*(V-1)//2 - E
    E3 = sum(1 for c in Ed.values() if c == 3)
    # degree and A_k at each u
    Ak_list = []
    for u in us:
        A = [0]*5
        for f in K:
            cs = coeff_signs(Cm, f, u)
            assert 0 not in cs
            A[cs.count(-1)] += sg[f]
        Ak_list.append(A)
    d = Ak_list[0][0]
    for A in Ak_list:
        assert A[0] == d and A[4] == d, "degree depends on u?"
    R.update(V=V, E=E, F=F, M=M, E3=E3, p=p, q=q, d=d, Ak=Ak_list)
    # holes
    I = 0; pairs = []  # (v, T, lambdas dict, sign of T on P-v)
    corner = {}
    newedge_count = {}
    for v in Sall:
        rest = [x for x in Sall if x != v]
        Kv = cfg.facets(rest)
        assert set(x for f in Kv for x in f) == set(rest)
        Nv = {f: o for f, o in Kv.items() if f not in K}
        # K-facets not at v must be facets of P-v
        for f in K:
            if v not in f: assert f in Kv and Kv[f] == K[f]
        Edv = edges_of(Kv)
        iv = sum(1 for e in Edv if e not in Ed)
        for e in Edv:
            if e not in Ed: newedge_count[e] = newedge_count.get(e, 0) + 1
        I += iv
        star = [f for f in K if v in f]
        mv = len(set(x for f in star for x in f)) - 1
        qv = sum(1 for f in star if sg[f] < 0)
        lv = sum(1 for e, c in Ed.items() if v in e and c == 3)
        # triangles of N_v
        tri = {}
        for T in Nv:
            for t in combinations(T, 3): tri[t] = tri.get(t, 0) + 1
        inner = [t for t, c in tri.items() if c == 2]
        border = [t for t, c in tri.items() if c == 1]
        assert all(c <= 2 for c in tri.values())
        assert len(Nv) == mv - 3 + iv, (len(Nv), mv, iv)
        assert len(inner) == mv - 4 + 2*iv
        assert len(border) == 2*mv - 4 == len(star)
        assert set(tuple(sorted(t+(v,))) for t in border) == set(star)
        Ncnt = [0]*5; nj = [0]*5; wv = 0
        for T in Nv:
            S = T + (v,)
            L = {i: lam(cfg, Cm, S, i) for i in S}
            # border triangle lambda = sign of K-tetrahedron
            for i in T:
                t = tuple(x for x in T if x != i)
                if tri[t] == 1:
                    assert L[i] == sg[tuple(sorted(t+(v,)))]
            # T on P-v has sign opposite to lambda_v
            sT = Nv[T]*Cm.phi(T)
            assert sT == -L[v]
            a = sum(1 for i in T if L[i] > 0)
            c = 1 if a == 4 else (-1 if a == 0 else 0)
            wv += c; Ncnt[a] += 1
            j = sum(1 for t in combinations(T, 3) if tri[t] == 2); nj[j] += 1
            pairs.append((v, T, L, sT, a, c))
        # inner triangle positive from exactly one side
        for t in inner:
            Ts = [T for T in Nv if set(t) <= set(T)]
            vals = []
            for T in Ts:
                i = [x for x in T if x not in t][0]
                vals.append(lam(cfg, Cm, T+(v,), i))
            assert sorted(vals) == [-1, 1]
        # W_v(u) directly from K
        if checkW:
            for u in us:
                W = 0
                for f in star:
                    cs = coeff_signs(Cm, f, u)
                    if all(cs[k] > 0 for k in range(4) if f[k] != v): W += sg[f]
                assert W == wv, ("W_v != sum c(T)", v, W, wv)
        corner[v] = dict(mv=mv, qv=qv, lv=lv, iv=iv, w=wv, N=Ncnt, nj=nj, nN=len(Nv))
    R.update(I=I, corner=corner, pairs=pairs, newedge=newedge_count, K=K, sg=sg)
    return R
