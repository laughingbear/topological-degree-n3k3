"""random H with random edge spheres, random K: Lemma S0 / Theorem S / Theorem T; S-a hemisphere; GUESS 2 climb."""
import sys, random, time
from fractions import Fraction as Fr
from t73a import *
from r69 import randP
seed = int(sys.argv[1]); rng = random.Random(seed); mode = sys.argv[2]
def rsph(H, rng):
    n = len(H); return [prim(gcross(H[j], H[(j+1) % n], rand_vec(rng, 10**6))) for j in range(n)]
fails = []; cnt = 0; ratios = set(); mx = {}
def up(k, v):
    if k not in mx or v > mx[k]: mx[k] = v
t0 = time.time()
if mode == 'rand':
    while time.time() - t0 < float(sys.argv[3]):
        n = rng.randint(3, 12); H = randP(n, rng); K = randP(rng.randint(3, 16), rng); nS = rand_vec(rng, 10**6)
        try:
            sph = rsph(H, rng)
            for md in ('S', 'T'):
                R = split_test(H, K, nS, mode=md, sph=sph)
                if R is None: continue
                cnt += 1
                if R['E'] != 0: ratios.add(Fr(R['res'], R['E']))
                s = abs(R['lkp'] + R['lkm'])
                ok = R['chain_ok'] and R['perj_excess'] <= 0 and R['cross_ok'] and s <= R['refined'] <= R['bound'] and abs(R['E']) <= R['m']*R['r']
                if not ok: fails.append((md, n, R['chain_ok'], R['perj_excess'], R['cross_ok'], s, R['refined'], R['bound']))
                up(md + ' |lk+E|-bound', s - R['bound']); up(md + ' |lk|-bound-mr', abs(R['lk']) - R['bound'] - R['m']*R['r'])
                up(md + ' |lk| - 1/2 sum cnt (GUESS2 / no error)', abs(R['lk']) - Fr(sum(R['cnt']), 2))
        except Degenerate: continue
    print('rand seed', seed, 'tests', cnt, 'ratios', ratios, 'fails', len(fails), fails[:5]); print(mx)
def hemi(n, rng, nH):
    out = []
    while len(out) < n:
        v = rand_vec(rng, 10**6)
        if dot(v, nH) > 0: out.append(v)
        elif dot(v, nH) < 0: out.append(neg(v))
    return out
def objective(H, sph, K, kind):
    HE, KE = poly_edges(H), poly_edges(K)
    lk = lk_fan(HE, KE)
    if kind == 'S': c = [ncross(sph[j], KE) for j in range(len(H))]
    else: c = [ncross(prim(gcross(H[j-1], H[j], H[(j+1) % len(H)])), KE) for j in range(len(H))]
    return sum(c) - 2*abs(lk), lk, sum(c)
if mode in ('climbSa', 'climbG2', 'climbTa'):
    # minimise sum c_j(K) - 2|lk(H,K)| ; Sa/Ta: H in open hemisphere (theorem says >= 0); G2: H unrestricted (GUESS 2)
    best_overall = 10**9; T = float(sys.argv[3]); runs = 0
    while time.time() - t0 < T:
        runs += 1
        n = rng.randint(4, 9); nH = (1, 0, 0, 0)
        H = hemi(n, rng, nH) if mode != 'climbG2' else randP(n, rng)
        sph = rsph(H, rng); kind = 'T' if mode == 'climbTa' else 'S'
        k = rng.randint(6, 18); K = randP(k, rng)
        try: f, lk, c = objective(H, sph, K, kind)
        except Degenerate: continue
        for it in range(400):
            K2 = list(K); i = rng.randrange(k)
            sc = rng.choice([10**6, 3*10**5, 10**5])
            K2[i] = tuple(x + rng.randint(-sc, sc) for x in K2[i])
            if mode == 'climbG2' and rng.random() < 0.2:
                H2 = list(H); i2 = rng.randrange(n); H2[i2] = tuple(x + rng.randint(-sc, sc) for x in H2[i2]); sph2 = rsph(H2, rng)
            else: H2, sph2 = H, sph
            try: f2, lk2, c2 = objective(H2, sph2, K2, kind)
            except Degenerate: continue
            if f2 <= f and lk2 != 0 or f2 < f: K, H, sph, f, lk, c = K2, H2, sph2, f2, lk2, c2
        if lk != 0 and f < best_overall: best_overall = f; bestrec = (n, k, lk, c)
        if f < 0: fails.append((H, sph, K, f, lk, c)); break
    print(mode, 'seed', seed, 'runs', runs, 'best min (sum c - 2|lk|) with lk != 0:', best_overall, bestrec if best_overall < 10**9 else None, 'NEGATIVE found' if fails else 'none negative')
    if fails:
        import json; json.dump([[list(map(list, H)), [list(s) for s in sph], [list(v) for v in K]] for H, sph, K, f, lk, c in fails], open('neg_%s_%d.json' % (mode, seed), 'w'))
