"""T5 hill climb: maximise Xi_min (sum over K-halves of min over chain parity of min over spoke signs of total doubled overcharge),
tie-break: same with slack 1 (near-misses), then unavoidable non-simple planes."""
import sys, json, random, time, glob
sys.path.insert(0, '/home/claude/review74/work')
from t5 import *
def score(P, rng):
    V = len(P); A, B = AB(P); mu = [min(x, y) for x, y in zip(A, B)]
    n0 = tilt(vplane(P, min(range(V), key=lambda j: mu[j])), rng)
    s1 = s2 = s3 = 0; x2 = 0
    for kpar in (0, 1):
        best = None
        for par in (0, 1):
            H, js, sph, ys, K, tab, idok, lk = half_tables(P, par, kpar, n0, rng, -1, False)
            if not idok: raise RuntimeError('identity')
            n = len(H); betas = [crosscount(sph[k], K) for k in range(n)]
            c0 = lambda k, s, t: min(max(0, 2*abs(tab[k][(s, t, g)]['T']) - betas[k]) for g in (0, 1))
            c1 = lambda k, s, t: min(max(0, 2*abs(tab[k][(s, t, g)]['T']) - betas[k] + 2) for g in (0, 1))
            bad = lambda k, s, t: 0 if any(tab[k][(s, t, g)]['simple'] for g in (0, 1)) else 1
            v = (cyc_dp(n, c0)[0], cyc_dp(n, c1)[0], cyc_dp(n, bad)[0])
            if best is None or v < best: best = v
        s1 += best[0]; s2 += best[1]; s3 += best[2]
    return (s1, s2, s3)
if __name__ == '__main__':
    seed = int(sys.argv[1]); T_end = time.time() + float(sys.argv[2]); rng = random.Random(seed)
    starts = sys.argv[3].split(',')
    best_all = None; it = 0
    while time.time() < T_end:
        st = starts[it % len(starts)]; it += 1
        V = int(st[1:]) if st[0] in 'rse' else None
        if st[0] == 'r': P = randP(V, rng)
        elif st[0] == 'e': P = screw(V, V//2-1, V//2-2, rng)
        elif st[0] == 'd': nn = int(st[1:]); P = doubled(nn, nn, rng, rng.choice([1e-2, 3e-2]), 'next', base=rec(nn, rng))
        else:
            fs = sorted(glob.glob('/home/claude/w46/g3best_*.json')); P = [tuple(p) for p in json.load(open(rng.choice(fs)))['P']]
        try: s = score(P, rng)
        except (Degenerate, AssertionError, ZeroDivisionError): continue
        steps = 0
        while steps < 120 and time.time() < T_end:
            steps += 1; Q = list(P); i = rng.randrange(len(P)); R = 10**rng.choice([4, 5, 6])
            Q[i] = tuple(c + rng.randint(-R, R) for c in Q[i])
            try: s2 = score(Q, rng)
            except (Degenerate, AssertionError, ZeroDivisionError): continue
            if s2 >= s: P, s = Q, s2
        print(json.dumps({'start': st, 'V': len(P), 'score': s, 'steps': steps}), flush=True)
        if best_all is None or s > best_all[0]:
            best_all = (s, P); json.dump({'P': P, 'score': s}, open(f'c5best_{seed}.json', 'w'))
