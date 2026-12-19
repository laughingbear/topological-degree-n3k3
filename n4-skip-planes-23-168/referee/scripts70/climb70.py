"""usage: climb70.py MODE V SECS SEED START   MODE: x2min (s*x2 - halfsummin), ax2min (|x2| - halfsummin), x2b (s*x2 - b)
START: rand | rec | screw | dblT (T=theta, partially doubled record)"""
import sys, random, json, time, math
from r70 import *
from dbl import doubled
MODE, V, SECS, SEED, START = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = random.Random(SEED)
def ev(P):
    G = poly_edges(P); x = lk_fan(G, aedges(G)); x2 = lk_fan(G, aedges(skip_edges(P)))
    A, B = AB_counts(P); b = sum(B)/2; hm = sum(min(p, q) for p, q in zip(A, B))/2
    s = 1 if x > 0 else (-1 if x < 0 else (1 if x2 >= 0 else -1))
    if MODE == 'x2min': v = s*x2 - hm
    elif MODE == 'ax2min': v = abs(x2) - hm
    elif MODE == 'x2b': v = s*x2 - b
    return v, (x, x2, b, hm)
def start():
    if START == 'rand': return randP(V, rng)
    if START == 'rec': return rec(V, rng)
    if START == 'screw': return screw(V, V//2 - 1, V//2 - 2, rng)
    if START.startswith('dbl'):
        th = float(START[3:]); n = round(V/(1+th)); return doubled(n, V - n, rng, rng.choice([1e-3, 1e-2, 3e-2]), rng.choice(['rand', 'next']))
t0 = time.time(); g = None; log = open(f'c70_{MODE}_{V}_{START}_{SEED}.log', 'w'); nst = 0
while time.time() - t0 < SECS:
    P = start()
    try: cur, info = ev(P)
    except Degenerate: continue
    nst += 1; print(f'{time.time()-t0:.0f}s start#{nst} val={cur} info={info}', file=log, flush=True)
    T = 1.0
    for st in range(2500):
        if time.time() - t0 > SECS: break
        Q = list(P); k = rng.randrange(V); sc = rng.choice([S//1000, S//100, S//10, S//3])
        Q[k] = tuple(t + rng.randint(-sc, sc) for t in Q[k])
        if rng.random() < 0.2:
            k2 = rng.randrange(V); Q[k2] = tuple(t + rng.randint(-sc, sc) for t in Q[k2])
        try: v, inf = ev(Q)
        except Degenerate: continue
        if v >= cur or rng.random() < math.exp((v - cur)/max(T, 1e-3)):
            P, cur, info = Q, v, inf
            if g is None or v > g:
                g = v; print(f'{time.time()-t0:.0f}s best={g} info={inf}', file=log, flush=True)
                json.dump({'MODE': MODE, 'V': V, 'val': g, 'info': inf, 'P': [list(p) for p in Q]}, open(f'c70best_{MODE}_{V}_{START}_{SEED}.json', 'w'))
        T *= 0.997
print(f'FINAL {MODE} V={V} start={START} seed={SEED} starts={nst} best={g}', file=log, flush=True)
