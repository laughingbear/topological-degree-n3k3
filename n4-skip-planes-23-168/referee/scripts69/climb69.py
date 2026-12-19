"""usage: climb69.py MODE V SECS SEED START
MODE: B0x (max |x| s.t. B==0), B0z (max |z| s.t. B==0), B0w (max |wt| s.t. B==0), B0zb (max z-b starting at B==0, unconstrained),
      x2b (max x2-b), spb (max s+ - b), smb (max s- - b), unsb (max unsigned strip crossings - 2b), wt2b (max wt-2b, x>=0 orient), Zb (max z-b)
START: band | rec | rand | climbB0 (first descend sum B to 0)"""
import sys, random, json, time, math
from r69 import *
from band import band
MODE, V, SECS, SEED, START = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = random.Random(SEED)
def sumB(P): return sum(AB_counts(P)[1])
def strip(R):
    s_p = R['Dp']; s_m = R['mDp']
    return s_p, s_m
def val(P):
    if MODE.startswith('B0'):
        if sumB(P): return None
        if MODE == 'B0x': x = X(P); return abs(x), (x,)
        R = full(P, rng)
        if MODE == 'B0z': return abs(R['z']), (R['x'], R['z'], R['wt'])
        if MODE == 'B0w': return abs(R['wt']), (R['x'], R['z'], R['wt'])
        if MODE == 'B0zb': return R['z'] * (1 if R['x'] >= 0 else -1) - R['b'], (R['x'], R['z'], R['b'])
    R = full(P, rng); sgn = 1 if R['x'] >= 0 else -1
    if R['x'] == 0:
        b = R['b']; q = {'Zb': R['z'], 'x2b': R['x2'], 'spb': R['Dp'][0], 'smb': R['mDp'][0], 'wt2b': R['wt']/2}.get(MODE)
        if q is not None: sgn = 1 if q >= 0 else -1   # mirror: orientation with x>=0 flips signs of x,z,x2,y2,s+-? (mirror = reflect coords)
    b = R['b']
    if MODE == 'Zb': v = sgn*R['z'] - b
    elif MODE == 'x2b': v = sgn*R['x2'] - b
    elif MODE == 'spb': v = sgn*R['Dp'][0] - b
    elif MODE == 'smb': v = sgn*R['mDp'][0] - b
    elif MODE == 'unsb': v = R['Dp'][2] + R['mDp'][2] - 2*b
    elif MODE == 'unsb4': v = R['Dp'][2] + R['mDp'][2] - 4*b
    elif MODE == 'unsV': v = (R['Dp'][2] + R['mDp'][2]) - 6*b
    elif MODE == 'wt2b': v = sgn*R['wt'] - 2*b
    return v, (R['x'], R['z'], R['wt'], R['x2'], R['y2'], R['Dp'], R['mDp'], b, R['a'])
def start():
    if START == 'band': return band(V, rng, rng.choice([0.7, 1, 1.5]), rng.choice([0, 2, 3]), 0.3)
    if START == 'rec': return rec(V, rng)
    if START == 'rand': return randP(V, rng)
    if START == 'climbB0':
        P = randP(V, rng); cur = sumB(P)
        for st in range(20000):
            if cur == 0: return P
            Q = list(P); k = rng.randrange(V); sc = rng.choice([S//1000, S//100, S//10, S])
            Q[k] = tuple(t + rng.randint(-sc, sc) for t in Q[k])
            try: v = sumB(Q)
            except Degenerate: continue
            if v <= cur: P, cur = Q, v
        return None
t0 = time.time(); g = None; log = open(f'c69_{MODE}_{V}_{START}_{SEED}.log', 'w'); nst = 0
while time.time() - t0 < SECS:
    P = start()
    if P is None: print('B0 descent failed', file=log, flush=True); continue
    try: r = val(P)
    except Degenerate: continue
    if r is None: continue
    cur, info = r; nst += 1
    print(f'{time.time()-t0:.0f}s start#{nst} val={cur} info={info}', file=log, flush=True)
    T = 1.0
    for st in range(1500):
        if time.time() - t0 > SECS: break
        Q = list(P); k = rng.randrange(V); sc = rng.choice([S//1000, S//100, S//10, S//3])
        Q[k] = tuple(t + rng.randint(-sc, sc) for t in Q[k])
        if rng.random() < 0.2:
            k2 = rng.randrange(V); Q[k2] = tuple(t + rng.randint(-sc, sc) for t in Q[k2])
        try: r = val(Q)
        except Degenerate: continue
        if r is None: continue
        v, inf = r
        if v >= cur or rng.random() < math.exp((v - cur) / max(T, 1e-3)):
            P, cur, info = Q, v, inf
            if g is None or v > g:
                g = v; print(f'{time.time()-t0:.0f}s best={g} info={inf}', file=log, flush=True)
                json.dump({'MODE': MODE, 'V': V, 'val': g, 'info': inf, 'P': [list(p) for p in Q]}, open(f'c69best_{MODE}_{V}_{START}_{SEED}.json', 'w'))
        T *= 0.997
print(f'FINAL {MODE} V={V} start={START} seed={SEED} starts={nst} best={g}', file=log, flush=True)
