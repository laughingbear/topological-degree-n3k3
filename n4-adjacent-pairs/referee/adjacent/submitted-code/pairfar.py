# Theorem Q (one neighbouring pair): U = {y, y+1} + Z,  Z pairwise non-adjacent, every z in [y+4, y-3]  (distance >= 3 from the pair).
# Claim: |S(U)| <= h(V-2-h)/2 for every map.   Steps tested exactly on real maps (sigma_j = s{y,y+1,j,j+1}):
#   (i)   Q_y := sum over a,c in {0,1} of w_y(C^(x^a Z^c))  <=  2(V-4-2k) + 2k - #{z: sigma_{z-1} = sigma_z}      (same for Q_x)
#   (ii)  B_z := w_z(M) + w_z(M^(U-z))  <=  V-3-k - [sigma_{z-1} != sigma_z]     for M = C^(N), N any subset of Z - z
#   (iii) the theorem itself
import itertools, random, sys, time
from real import facets, degs, flip, det
sg = lambda v: (v > 0) - (v < 0)
def families(V, kmax):
    out = []
    for k in range(1, kmax + 1):
        for Z in itertools.combinations(range(4, V - 2), k):          # y = 0, x = 1
            if all(Z[i + 1] - Z[i] >= 2 for i in range(k - 1)): out.append(Z)
    return out
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); T = float(sys.argv[2]); t0 = time.time(); n = dict(maps=0, thm=0, thm_eq=0, Q=0, Q_eq=0, B=0, B_eq=0); bad = 0
    FAM = {V: families(V, 3) for V in range(8, 14)}
    while time.time() - t0 < T:
        V = rng.randint(8, 13); F = facets(V)
        if rng.random() < 0.4: C0 = [[rng.randint(-30, 30) for _ in range(4)] for _ in range(V)]
        else:
            ts = sorted(rng.sample(range(-25, 26), V)); s_ = [rng.choice((1, 1, -1)) for _ in range(V)]
            C0 = [[s_[i] * (-1) ** i * t ** kk + (rng.randint(-1, 1) if kk == 0 else 0) for kk in range(4)] for i, t in enumerate(ts)]
        r = rng.randrange(V); C = C0[r:] + C0[:r]; u = [rng.randint(-50, 50) for _ in range(4)]   # rotate so that the pair is (0,1)
        try:
            cache = {}
            def dw(N):
                N = tuple(sorted(N))
                if N not in cache: cache[N] = degs(flip(C, N), u, F)
                return cache[N]
            d0, _ = dw(()); n['maps'] += 1
            sig = {j: sg(det([C[0], C[1], C[j], C[(j + 1) % V]])) for j in range(2, V - 1)}
            for Z in rng.sample(FAM[V], min(6, len(FAM[V]))):
                k = len(Z); U = (0, 1) + Z; h = k + 2; S = d0 - dw(U)[0]; n['thm'] += 1; n['thm_eq'] += abs(S) == h * (V - 2 - h) // 2
                if 2 * abs(S) > h * (V - 2 - h): bad += 1; print('THEOREM Q FAILS', V, U, S, C)
                same = sum(sig[z - 1] == sig[z] for z in Z)
                for (v, o) in ((0, 1), (1, 0)):
                    Q = sum(dw(tuple(([o] if a else []) + (list(Z) if c else [])))[1][v] for a in (0, 1) for c in (0, 1))
                    lim = 2 * (V - 4 - 2 * k) + 2 * k - same; n['Q'] += 1; n['Q_eq'] += abs(Q) == lim
                    if abs(Q) > lim: bad += 1; print('STEP (i) FAILS', V, U, v, Q, lim, C)
                for z in Z:
                    rest = [t for t in Z if t != z]
                    for rr in range(len(rest) + 1):
                        for N in itertools.combinations(rest, rr):
                            N2 = tuple(sorted(set(U) - {z} - set(N))); B = dw(N)[1][z] + dw(N2)[1][z]
                            lim = V - 3 - k - (sig[z - 1] != sig[z]); n['B'] += 1; n['B_eq'] += abs(B) == lim
                            if abs(B) > lim: bad += 1; print('STEP (ii) FAILS', V, U, z, N, B, lim, C)
        except ZeroDivisionError: continue
    print(n, 'failures', bad)
