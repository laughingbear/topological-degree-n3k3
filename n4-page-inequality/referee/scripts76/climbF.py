import sys, random, json, time
sys.path[:0] = ['/home/claude/review76/work', '/home/claude/w46', '/home/claude/arch/review73/work']
from f14 import *
from r69 import rec, screw, randP
seed, obj, secs = int(sys.argv[1]), sys.argv[2], float(sys.argv[3]); ns = [int(t) for t in sys.argv[4].split(',')]
rng = random.Random(seed)
def score(H):
    n = len(H)
    try:
        x = xH(H, rng)
        if obj == 'W':
            r = rand_vec(rng, 10**6); om = [phi_parts(H, k, rand_vec(rng, 10**6), r)[2] for k in range(n)]
            neg_ = [-o for o in om]
            # both orientations: mirror flips x and omega
            return max(x - sum(max(0, o) for o in om), -x - sum(max(0, o) for o in neg_)), x
        else:
            if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = -x
            mp = []; mP = []
            for k in range(n):
                best, bP = min_phi(H, k, rng, nth=24); mp.append(best[0]); mP.append(bP)
            return (x - sum(mp) if obj == 'T5' else x - sum(mP)), x
    except (Degenerate, AssertionError, ZeroDivisionError):
        return None, None
H0 = [tuple(p) for p in json.load(open(sys.argv[5]))['H']]
for n in ns:
    T_end = time.time() + secs; best = None
    while time.time() < T_end:
        st = 'file'; H = list(H0)
        if False: H = rec(n, rng) if st == 'rec' and n % 2 else (screw(n, rng.randint(1, n//2-1), rng.randint(1, max(1, n//2-2)), rng) if st != 'rand' else randP(n, rng))
        s, x = score(H)
        if s is None: continue
        for step in range(150):
            if time.time() > T_end: break
            Q = list(H); i = rng.randrange(n); R = 10**rng.choice([3, 4, 5, 6]); Q[i] = tuple(c + rng.randint(-R, R) for c in Q[i])
            s2, x2 = score(Q)
            if s2 is not None and s2 >= s: H, s, x = Q, s2, x2
        if best is None or s > best[0]: best = (s, x, st, H); json.dump({'H': H, 'score': s, 'x': x}, open(f'best_{obj}_{n}_{seed}.json', 'w'))
        print(json.dumps({'n': n, 'obj': obj, 'start': st, 'score': s, 'x': x}), flush=True)
    print('BEST', n, obj, best[:3], flush=True)
