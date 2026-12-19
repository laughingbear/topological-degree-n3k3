# Theorem E: V even, Gamma_ev in open hemisphere h1, Gamma_od in open hemisphere h2. Samples + climb on x.
import sys, random, time, json, math
from r70 import *
rng = random.Random(int(sys.argv[1])); NS = int(sys.argv[2]); SECS = float(sys.argv[3]); V = int(sys.argv[4]) if len(sys.argv) > 4 else 12
def dot(u, v): return sum(a*b for a, b in zip(u, v))
def inH(p, h): return dot(p, h) > 0
def sample(V, h1, h2):
    P = []
    for k in range(V):
        h = h1 if k % 2 == 0 else h2
        p = rand_vec(rng, S)
        if dot(p, h) < 0: p = neg(p)
        if dot(p, h) == 0: return None
        P.append(p)
    return P
def check(P, log=True):
    R = lemmaS(P); V = R['V']
    F = full(P, rng)
    ok = dict(xev0=R['xev'] == 0, xod0=R['xod'] == 0, x2_eq_mpar=R['x2'] == R['mpar'],
              x2bound=abs(R['x2']) <= R['halfsummin'] + V/2)
    s = 1 if R['x'] >= 0 else -1
    ex = 2*abs(R['x']) - F['a'] - s*R['x2']     # <= 0 by batch-69 (x>=0 orientation)
    return R, F, ok, ex
bad = 0; agg = {}
def upd(k, v):
    if k not in agg or v > agg[k]: agg[k] = v
for i in range(NS):
    VV = rng.choice(range(6, 17, 2))
    h1, h2 = rand_vec(rng, 100), rand_vec(rng, 100)
    P = sample(VV, h1, h2)
    if P is None: continue
    try: R, F, ok, ex = check(P)
    except Degenerate: continue
    if not all(ok.values()): bad += 1; print('FAIL', ok, R['V'])
    upd('2|x|-a-x2', ex); upd('|x|-V^2/4', abs(R['x']) - VV*VV/4); upd('|x2|-halfsummin', abs(R['x2']) - R['halfsummin'])
print('samples', NS, 'fails', bad, agg, flush=True)
# climb: maximise |x| keeping h1/h2 hemisphere conditions (sufficient for Thm E hypothesis)
t0 = time.time(); best = None
while time.time() - t0 < SECS:
    h1, h2 = rand_vec(rng, 100), rand_vec(rng, 100)
    P = sample(V, h1, h2)
    if P is None: continue
    try: cur = abs(X(P))
    except Degenerate: continue
    T = 2.0
    for st in range(3000):
        Q = list(P); k = rng.randrange(V); sc = rng.choice([S//1000, S//100, S//10, S//3])
        Q[k] = tuple(t + rng.randint(-sc, sc) for t in Q[k])
        if not inH(Q[k], h1 if k % 2 == 0 else h2): continue
        try: v = abs(X(Q))
        except Degenerate: continue
        if v >= cur or rng.random() < math.exp((v - cur)/T): P, cur = Q, v
        T = max(T*0.998, 0.05)
    try: R, F, ok, ex = check(P)
    except Degenerate: continue
    print(f'climb V={V} |x|={abs(R["x"])} V^2/4={V*V/4} x2={R["x2"]} mpar={R["mpar"]} a={F["a"]} b={R["b"]} halfsummin={R["halfsummin"]} hemi(ev,od)={R["hemi_ev"]},{R["hemi_od"]} ok={all(ok.values())} 2|x|-a-x2={ex}', flush=True)
    if best is None or abs(R['x']) > best[0]:
        best = (abs(R['x']), P); json.dump({'V': V, 'x': R['x'], 'P': [list(p) for p in P]}, open(f'thmE_best_{V}.json', 'w'))
print('best |x|', best[0] if best else None)
