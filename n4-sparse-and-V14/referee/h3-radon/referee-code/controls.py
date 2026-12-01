# Hard controls for the Radon relaxation (referee).  Usage: python3 controls.py <authors' code dir> <seconds for hill climbing per target>
# Real configurations of HIGH degree with a half-space set U are brought into the affine form (all lifted vectors with
# positive last coordinate, U = the twisted set) and their exact chirotope is imposed on the authors' encoder (rad.py) and on mine:
#   (1) for every u in U, every N subset of U-u, both sides: fan sum (from rad.py's own clauses) == exact link degree;
#   (2) demand(U, K) is SAT at K = D := -deg L^(U) and UNSAT at K = D + 1.
# Sources: odd cyclic maps, cyclic maps with an inserted vertex, the ten maps of maps.json, hill-climbed point configurations.
import sys, json, time, itertools, random, collections
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, sys.argv[1])
import rad
from pysat.solvers import Glucose4
from myref import *
from myenc import MyEnc, solve
TL = float(sys.argv[2]) if len(sys.argv) > 2 else 60
rng = random.Random(11); nrng = np.random.default_rng(11)
f_b = lambda b, h: h * b - h * (h - 1) // 2

def halfspace_sets(C, h):
    V = len(C); A0 = np.array(C, float); A0 = A0 / np.abs(A0).max(); out = []
    for U in itertools.combinations(range(V), h):
        A = np.array([-A0[k] if k in U else A0[k] for k in range(V)])
        r = linprog(np.zeros(4), A_ub=A, b_ub=-np.ones(V), bounds=[(None, None)] * 4, method='highs')
        if r.status == 0: out.append((U, r.x))
    return out

def to_affine(C, U, ell):
    """integer vectors L_k, positive multiples of (P_k, 1), such that L^(U) is a linear image of C (exact).  ell: float functional > 0 on U, < 0 off U"""
    sc = 10 ** 6 / max(abs(x) for x in ell); li = [int(round(x * sc)) for x in ell]
    val = [sum(a * b for a, b in zip(li, c)) for c in C]
    assert all((val[k] > 0) == (k in U) and val[k] != 0 for k in range(len(C))), 'functional lost its signs after rounding'
    while True:
        A = [[rng.randint(-9, 9) for _ in range(4)] for _ in range(3)] + [[-x for x in li]]
        if det4(A) != 0: break
    img = [tuple(sum(A[i][j] * c[j] for j in range(4)) for i in range(4)) for c in C]      # last coordinate = -ell(C_k): < 0 on U
    L = [tuple(-x for x in v) if k in U else v for k, v in enumerate(img)]
    assert all(v[3] > 0 for v in L)
    return L

def control(name, L, U, st, lines, full_limit=4):
    """L: integer vectors with positive last coordinate (affine form); U: twisted set"""
    V = len(L); F = facets(V); b = (V - 3) // 2; h = len(U)
    D = -deg(twist(L, U), randu(rng), F)
    if D < 0: L = [(-v[0],) + tuple(v[1:]) for v in L]; D = -D       # mirror image
    assert deg(L, randu(rng), F) == 0 and -deg(twist(L, U), randu(rng), F) == D
    chi = chirotope(L)
    # (1) all fans, through rad.py's clauses
    E = rad.Enc(V); fans = {}
    for u in U:
        oth = [k for k in U if k != u]
        for r in range(len(oth) + 1):
            for N in itertools.combinations(oth, r):
                for side in (1, -1): fans[(u, N, side)] = E.fan(u, N, side)
    sol = Glucose4(bootstrap_with=E.cl); assert sol.solve(assumptions=[E.var[S] * c for S, c in chi.items()]); model = set(l for l in sol.get_model() if l > 0); sol.delete()
    bad = 0
    for (u, N, side), (Pl, Ml) in fans.items():
        theirs = [(p in model) - (m in model) for p, m in zip(Pl, Ml)]
        ex = linkdeg(twist(L, N), u, randu(rng), F)
        if not (theirs == fan_signs(chi, V, u, N, side, F) == fan_geom(L, u, N, side, F) and sum(theirs) == ex): bad += 1
    st['fans compared'] += len(fans); st['fan mismatches'] += bad
    # (2) SAT controls
    kw = {} if h <= full_limit else dict(mixed=False, maxord=120)       # h >= 5: 120 orderings, sides all + / all - (a sound subset of the constraints)
    res = []
    for K in (D, D + 1):
        E = rad.Enc(V)
        for S, c in chi.items(): E.cl.append([E.var[S] * c])
        E.demand(U, K, **kw); res.append(E.solve())
    res2 = []
    for K in (D, D + 1):
        E = MyEnc(V); E.radon(); E.demand(U, K, mixed=(h <= 3)); res2.append(solve(E, 'cd19', assumptions=[E.var[S] * c for S, c in chi.items()])[0])
    ok = res == [True, False] and res2 == [True, False] and bad == 0
    st['controls'] += 1; st['controls passed'] += ok
    if D == f_b(b, h): st[f'controls AT the bound f_b(h): (V={V}, h={h})'] += 1
    lines.append(f'{"ok  " if ok else "FAIL"} {name}: V={V} b={b} h={h} U={U} D=-deg={D} f_b(h)={f_b(b,h)} | fans {len(fans)} mismatches {bad} | rad.py SAT@D,D+1: {res} | mine: {res2}')
    print(lines[-1], flush=True)
    return ok

def intmap(Cf, scale=10 ** 6):
    C = [tuple(int(round(x * scale)) for x in c) for c in Cf]
    assert all(det4([C[k] for k in S]) != 0 for S in itertools.combinations(range(len(C)), 4)); return C

def cyc(V): return [[(-1) ** i * c for c in (np.cos(np.pi * i / V), np.sin(np.pi * i / V), np.cos(3 * np.pi * i / V), np.sin(3 * np.pi * i / V))] for i in range(V)]

def fdeg(Cn, Fa, u):
    M = Cn[Fa].transpose(0, 2, 1); lam = np.linalg.solve(M, np.broadcast_to(u, (len(Fa), 4))[..., None])[..., 0]
    return int((np.sign(np.linalg.det(M)) * (lam > 0).all(1)).sum())

def climb(V, U, target, tl):
    """hill climbing on points in R^3 for -deg L^(U); returns integer points or None"""
    Fa = np.array(facets(V)); t0 = time.time(); best = (-99, None); sg = np.ones((V, 1)); sg[list(U)] = -1
    def val(P):
        C = np.hstack([P, np.ones((V, 1))]) * sg; return -fdeg(C, Fa, nrng.standard_normal(4))
    while time.time() - t0 < tl:
        P = nrng.standard_normal((V, 3)); s = abs(val(P)); stall = 0
        while stall < 400 and time.time() - t0 < tl:
            P2 = P.copy(); k = nrng.integers(V); P2[k] += nrng.choice([0.8, 0.3, 0.1, 0.03]) * nrng.standard_normal(3); s2 = abs(val(P2))
            stall = 0 if s2 > s else stall + 1
            if s2 >= s: P, s = P2, s2
            if s >= target: break
        if s > best[0]:
            Pi = [tuple(int(round(x * 2000)) for x in p) for p in P]; Li = lift(Pi)
            if all(det4([Li[k] for k in S]) != 0 for S in itertools.combinations(range(V), 4)) and abs(deg(twist(Li, U), randu(rng))) == s: best = (s, Pi)
        if best[0] >= target: break
    return best

if __name__ == '__main__':
    st = collections.Counter(); lines = []
    maps = {k: [tuple(int(x) for x in c) for c in v] for k, v in json.load(open(sys.argv[1] + '/maps.json')).items()}
    for V in (7, 9, 11, 13):
        Cc = cyc(V); maps[f'cyc{V}'] = intmap(Cc)
        new = [0.5 * a + 0.5 * b_ + 0.02 * e for a, b_, e in zip(Cc[3], Cc[4], nrng.standard_normal(4))]
        maps[f'ins{V+1}'] = intmap(Cc[:4] + [new] + Cc[4:])
    order = [k for k in maps if k.startswith(('cyc', 'ins'))] + [k for k in maps if not k.startswith(('cyc', 'ins'))]
    def do_maps(names):
        for name in names:
            C = maps[name]
            V = len(C); b = (V - 3) // 2; F = facets(V); d0 = deg(C, randu(rng), F); found = 0
            for h in range(1, b + 2):
                HS = halfspace_sets(C, h)
                if not HS: continue
                rng.shuffle(HS)
                # prefer sets with adjacent vertices and with vertices at distance 2
                HS.sort(key=lambda t: -sum(1 for x in t[0] for y in t[0] if (x - y) % V in (1, 2)))
                pick = HS[:2] + HS[-1:] if len(HS) > 3 else HS
                for U, ell in pick:
                    try: L = to_affine(C, U, list(ell))
                    except AssertionError as e: st['skipped (rounding)'] += 1; continue
                    control(f'{name} (deg {d0}) half-space set', L, U, st, lines); found += 1
            print(f'{name}: V={V} deg={d0}: {found} half-space sets used as controls', flush=True)
    do_maps(order[:8])
    # hill-climbed configurations aiming at the bound f_b(h)
    targets = [(8, 2), (10, 2), (12, 2), (14, 2), (9, 3), (10, 3), (12, 3), (11, 4), (12, 4), (13, 4), (14, 3)]
    for V, h in targets:
        b = (V - 3) // 2; f = f_b(b, h); done = 0
        cands = [(0, 1), (0, 2), (0, 4)] if h == 2 else [(0, 1, 3), (0, 2, 4), (0, 1, 2), (0, 2, 5)] if h == 3 else [(0, 1, 3, 4), (0, 2, 4, 6), (0, 1, 2, 3), (0, 1, 3, 5)]
        for U in cands:
            s, Pi = climb(V, U, f, TL / len(cands))
            if Pi is None: continue
            control(f'hill-climbed (reached {s} of f={f})', lift(Pi), U, st, lines); done += 1
            print(f'hill climb V={V} h={h} U={U}: reached |deg| = {s} (bound f = {f})', flush=True)
    do_maps(order[8:])
    print()
    for k, v in sorted(st.items()): print(v, k)
