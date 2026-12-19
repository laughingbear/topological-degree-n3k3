"""usage: climb71.py MODE V SECS SEED START
MODE sig: |sigma| - Smu/2 ; ev: max(|x(ev)|-Sb_odd/2, |x(od)|-Sb_even/2) (Y-term-free GUESS, T7i);
     qp: |x(ev)| - (Sb/2 + V/4 minb) (Q' without constant); x2h: s*x2 - Smu/2 (GUESS b) ; x23b: |x2| - 3b
START rand | screw | dbl (fully doubled record) | dblT"""
import sys, random, json, time, math
from fractions import Fraction as Fr
from r70 import *
from dbl import doubled
MODE, V, SECS, SEED, START = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = random.Random(SEED)
def ev(P):
    A, B = AB_counts(P); mu = [min(a, b) for a, b in zip(A, B)]; Smu = sum(mu)
    e, o = halves(P); Ee, Eo = edges_of(e), edges_of(o)
    if MODE in ('sig', 'ev', 'qp'):
        xe = lk_fan(Ee, aedges(Ee)); xo = lk_fan(Eo, aedges(Eo))
        if MODE == 'sig': return abs(xe + xo) - Fr(Smu, 2), (xe, xo, Smu)
        be = [crossings(P, j, Ee) for j in range(1, V, 2)]; bo = [crossings(P, j, Eo) for j in range(0, V, 2)]
        if MODE == 'ev': v = max(abs(xe) - Fr(sum(be), 2), abs(xo) - Fr(sum(bo), 2))
        else: v = max(abs(xe) - Fr(sum(be), 2) - Fr(V, 4)*min(be), abs(xo) - Fr(sum(bo), 2) - Fr(V, 4)*min(bo))
        return v, (xe, xo, sum(be), sum(bo), Smu)
    G = poly_edges(P); x2 = lk_fan(G, aedges(skip_edges(P)))
    if MODE == 'x23b': return abs(x2) - Fr(3*sum(B), 2), (x2, sum(B))
    x = lk_fan(G, aedges(G)); s = 1 if x >= 0 else -1
    return s*x2 - Fr(Smu, 2), (x, x2, Smu)
def start():
    if START == 'rand': return randP(V, rng)
    if START == 'screw': return screw(V, V//2 - 1, V//2 - 2, rng)
    if START == 'dbl': n = V//2; return doubled(n, n, rng, rng.choice([1e-3, 1e-2, 3e-2]), rng.choice(['rand', 'next']), base=rec(n, rng))
    if START.startswith('dbl'):
        th = float(START[3:]); n = round(V/(1+th)); return doubled(n, V - n, rng, rng.choice([1e-3, 1e-2, 3e-2]), rng.choice(['rand', 'next']))
t0 = time.time(); g = None; log = open(f'c71_{MODE}_{V}_{START}_{SEED}.log', 'w'); nst = 0; nev = 0
while time.time() - t0 < SECS:
    P = start()
    if len(P) != V: continue
    try: cur, info = ev(P)
    except Degenerate: continue
    nst += 1; print(f'{time.time()-t0:.0f}s start#{nst} val={float(cur)} info={info}', file=log, flush=True)
    T = 2.0
    for st in range(1500):
        if time.time() - t0 > SECS: break
        Q = list(P); k = rng.randrange(V); sc = rng.choice([S//1000, S//100, S//10, S//3])
        Q[k] = tuple(t + rng.randint(-sc, sc) for t in Q[k])
        if rng.random() < 0.2:
            k2 = rng.randrange(V); Q[k2] = tuple(t + rng.randint(-sc, sc) for t in Q[k2])
        try: v, inf = ev(Q); nev += 1
        except Degenerate: continue
        if v >= cur or rng.random() < math.exp(float(v - cur)/max(T, 1e-3)):
            P, cur, info = Q, v, inf
            if g is None or v > g:
                g = v; print(f'{time.time()-t0:.0f}s best={float(g)} info={inf}', file=log, flush=True)
                json.dump({'MODE': MODE, 'V': V, 'val': float(g), 'info': [int(t) for t in inf], 'P': [list(p) for p in Q]}, open(f'c71best_{MODE}_{V}_{START}_{SEED}.json', 'w'))
        T *= 0.997
print(f'FINAL {MODE} V={V} start={START} seed={SEED} starts={nst} evals={nev} best={float(g) if g is not None else None}', file=log, flush=True)
