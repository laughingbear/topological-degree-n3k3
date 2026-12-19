"""T4/T5: Lemma Q exact tests (bound, exact chain identity, simplicity of every dQ_j, per-j and Y_0 bounds)."""
import sys, random, math, time
from fractions import Fraction as Fr
from qlib import *
from r70 import *
seed = int(sys.argv[1]); mode = sys.argv[2]; SECS = float(sys.argv[3])
rng = random.Random(seed)
def rvec(R=10**6): return rand_vec(rng, R)
def sph_rand(H):
    n = len(H); return [sph_through(H[j], H[(j+1) % n], rvec()) for j in range(n)]
def sph_min(H, K, ncand=2):
    n = len(H); out = []; Kv = [e[0] for e in K]
    for j in range(n):
        best = None
        cands = [rvec() for _ in range(5)] + [tuple(10**7*x + rng.randint(-999, 999) for x in k) for k in Kv for _ in range(ncand)]
        for u in cands:
            s = sph_through(H[j], H[(j+1) % n], u)
            if not any(s): continue
            try: c = crosscount(s, K)
            except Degenerate: continue
            if best is None or c < best[0]: best = (c, s)
        out.append(best[1])
    return out
def s0_min(K, H, ntr=300):
    Kv = [e[0] for e in K]; best = None
    for t in range(ntr):
        if t < 20: s = rvec()
        else:
            a, b, c = rng.sample(Kv, 3)
            s = prim(gcross(*[tuple(10**7*x + rng.randint(-999, 999) for x in k) for k in (a, b, c)]))
        if not any(s): continue
        try: c0 = crosscount(s, K); crosscount(s, poly_edges(H))
        except Degenerate: continue
        if best is None or c0 < best[0]: best = (c0, s)
    return best[1]
def torus(n, al, be, r1, r2, phase=0.0, S=10**6, jit=30):
    return [tuple(int(round(S*f)) + rng.randint(-jit, jit) for f in (r1*math.cos(al*t+phase), r1*math.sin(al*t+phase), r2*math.cos(be*t), r2*math.sin(be*t)))
            for t in [2*math.pi*k/n + phase for k in range(n)]]
def instance():
    kind = rng.choice(['evod', 'evod', 'qprime', 'rand', 'torus', 'torus'])
    if kind in ('evod', 'qprime'):
        V = rng.choice(range(8, 23, 2)); src = rng.choice(['rand', 'rec', 'screw'])
        P = randP(V, rng) if src == 'rand' else (screw(V, V//2-1, V//2-2, rng) if src == 'screw' else screw(V, rng.randint(1, V//2), rng.randint(1, V//2), rng))
        ev, od = halves(P)
        if kind == 'evod':
            return kind + src, ev, aedges(edges_of(od)), None
        # Q': K = perturbed -H; S_j = P_j (planes of Gamma through ev edges); S_0 = perturbed P_m
        Kp = perturb([neg(p) for p in ev], rng, M=10**6, r=3)
        H = [tuple(10**6*x for x in p) for p in ev]
        sph = [prim(gcross(P[j-1], P[j], P[(j+1) % V])) for j in range(1, V, 2)]   # contains ev edge [p_{j-1},p_{j+1}]
        m = rng.randrange(len(sph)); n0 = tuple(10**6*x + rng.randint(-3, 3) for x in sph[m])
        return kind + src, H, poly_edges(Kp), (sph, n0)
    if kind == 'rand':
        n = rng.randint(4, 14); return kind, [rvec() for _ in range(n)], poly_edges([rvec() for _ in range(rng.randint(4, 14))]), None
    n = rng.randint(5, 16); m = rng.randint(5, 16)
    H = torus(n, rng.randint(1, 4), rng.randint(1, 4), 1.0, 0.6); K = torus(m, rng.randint(1, 4), rng.randint(1, 5), 0.6, 1.0, phase=0.37)
    if rng.random() < 0.5: H = [tuple(sum(Mx*h for Mx, h in zip(row, p)) for row in [[2,1,0,0],[0,1,1,0],[1,0,1,1],[0,0,1,3]]) for p in H]
    return kind, H, poly_edges(K), None
t0 = time.time(); cnt = {}; worst = {}; fails = []
while time.time() - t0 < SECS:
    kind, H, K, given = instance()
    try:
        if given is not None: sph, n0 = given; tag = 'given'
        elif mode == 'adv' or rng.random() < 0.5:
            sph = sph_min(H, K); n0 = s0_min(K, H); tag = 'min'
        else:
            sph = sph_rand(H); n0 = rvec(); tag = 'rand'
        R = lemmaQ_check(H, sph, n0, K)
    except (Degenerate, AssertionError, StopIteration, TypeError) as e:
        continue
    key = kind + '/' + tag; cnt[key] = cnt.get(key, 0) + 1
    ex = abs(R['lk']) - R['bound']
    if ex > 0: fails.append(('BOUND', key, R['lk'], R['bound']))
    if not R['identity']: fails.append(('IDENTITY', key, R['lk'], sum(R['qj']), R['y0']))
    if not R['simple']: fails.append(('SIMPLE', key, R['fail'][:3]))
    if not R['perj_ok']: fails.append(('PERJ', key))
    if not R['y0_ok']: fails.append(('Y0', key))
    # tightness: ratio |lk|/bound, and excess
    if abs(R['lk']) > 0:
        r = Fr(abs(R['lk'])) / R['bound'] if R['bound'] else Fr(10**9)
        if key not in worst or r > worst[key][0]: worst[key] = (r, R['lk'], R['bound'], R['cj'], R['c0'], len(H))
print('instances:', sum(cnt.values()), cnt)
print('fails:', len(fails), fails[:10])
for k, v in sorted(worst.items()): print(f'  max |lk|/bound [{k}] = {float(v[0]):.3f}  lk={v[1]} bound={v[2]} n={v[5]} c0={v[4]} sum cj={sum(v[3])}')
