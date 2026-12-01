# Lemma M (three determinant identities with exact values, criterion, twisting rules), Lemma B (bound, slot types), beta
import random, sys, itertools, time
sys.path.insert(0, sys.argv[1])          # authors' code dir, used ONLY to compare their model.beta with mine
from core import *
from beta_own import beta_dp, beta_brute
import model as AU
rng = random.Random(7)
sg = lambda x: (x > 0) - (x < 0)
# ---------- Lemma M
cnt = dict(slots=0, ident=0, crit_bad=0, twist_bad=0, ident_bad=0, closing=0)
for V in list(range(5, 15)) * 6:
    m = gen(V, rng); C0 = m.C
    for y in range(V):
        for N in [0] + [rng.randrange(1 << V) & ~(1 << y) for _ in range(3)]:
            C = twist(C0, N); a, x = (y - 1) % V, (y + 1) % V
            for j in m.slots(y):
                j1 = (j + 1) % V; cnt['slots'] += 1
                cnt['closing'] += (y == 0 or j == V - 1 or x == 0)
                p, q, tj, tj1 = m.p(y, j, N), m.q(y, j, N), m.tau(y, j, N), m.tau(y, j1, N)
                # twisting rules against the base signs
                e = lambda k: -1 if N >> k & 1 else 1
                if (p, q, tj, tj1) != (m.p(y, j) * e(a) * e(j) * e(j1), m.q(y, j) * e(x) * e(j) * e(j1), m.tau(y, j) * e(a) * e(x) * e(j), m.tau(y, j1) * e(a) * e(x) * e(j1)): cnt['twist_bad'] += 1
                cov = m.covers(y, j, N)
                if cov != (p == q == tj1 == -tj): cnt['crit_bad'] += 1
                if rng.random() < 0.25:        # exact identities with the true coefficients A,B,Gamma (Fractions, twisted vectors)
                    (A, B, G, Dl), _ = fsolve([C[a], C[j], C[j1], C[y]], [-t for t in C[x]])
                    d0 = idet([C[a], C[y], C[j], C[j1]])
                    ok = (idet([C[a], C[y], C[j], C[x]]) == -G * d0 and idet([C[a], C[y], C[j1], C[x]]) == B * d0 and idet([C[y], C[x], C[j], C[j1]]) == A * d0
                          and sg(G) == -tj * p and sg(B) == tj1 * p and sg(A) == p * q and sg(d0) == p and cov == (A > 0 and B > 0 and G > 0))
                    cnt['ident'] += 1; cnt['ident_bad'] += not ok
print('Lemma M:', cnt, flush=True)
# ---------- beta: my DP vs brute force vs authors' DP; closed form when y+-1 not in X
nb = bad_bf = bad_au = bad_cf = 0
for V in range(6, 14):
    for r in range(0, V):
        for X in itertools.combinations(range(1, V), r):
            b_ = beta_dp(V, X); nb += 1
            if V <= 8 and b_ != beta_brute(V, X): bad_bf += 1
            if b_ != AU.beta(V, set(X)): bad_au += 1
            if 1 not in X and V - 1 not in X and b_ != V - 3 - blocks(X, V): bad_cf += 1; print('closed form fails', V, X, b_)
print(f'beta: {nb} (V,X), V=6..13; my DP != brute force (V<=8): {bad_bf}; != authors model.beta: {bad_au}; != V-3-blocks when y+-1 not in X: {bad_cf}', flush=True)
# ---------- Lemma B and the bound beta on real maps, ALL twists of each map as base map
res = dict(maps=0, B_cases=0, B_fail=0, B_eq=0, beta_cases=0, beta_fail=0, beta_eq=0, nb_cases=0, nb_eq=0, slot_cases=0, slot_bad=0)
t0 = time.time(); budget = float(sys.argv[2])
Vs = [6, 7, 8, 9, 10, 11, 12, 13, 14]; it = 0
while time.time() - t0 < budget:
    V = Vs[it % len(Vs)]; it += 1
    m = gen(V, rng); T = Tab(m); res['maps'] += 1
    ys = range(V) if V <= 10 else rng.sample(range(V), 2)
    for y in ys:
        others = [k for k in range(V) if k != y]; nbr = {(y - 1) % V, (y + 1) % V}
        allX = [X for r in range(1, V) for X in itertools.combinations(others, r)]
        if V >= 11: allX = rng.sample(allX, 250) + [X for X in rng.sample(allX, min(len(allX), 2500)) if nbr & set(X)][:250]
        for X in allX:
            mx = int(np.abs(T.W[y] + T.W[y][T.Ns ^ mask(X)]).max())       # max over all base twists N0 (y in N0 is harmless: w_y ignores it)
            bt = beta_dp(V, tuple(sorted((x - y) % V for x in X)))
            res['beta_cases'] += 1; res['beta_eq'] += mx == bt
            if mx > bt: res['beta_fail'] += 1; print('BETA FAILS', V, y, X, mx, bt, m.C)
            if nbr & set(X): res['nb_cases'] += 1; res['nb_eq'] += mx == bt
            else:
                lim = V - 3 - blocks(X, V); res['B_cases'] += 1; res['B_eq'] += mx == lim
                if mx > lim: res['B_fail'] += 1; print('LEMMA B FAILS', V, y, X, mx, lim, m.C)
    # slot types of Lemma B, scalar, in random base twists
    for _ in range(30):
        y = rng.randrange(V); path = [(y + i) % V for i in range(2, V - 1)]
        X = rng.sample(path, rng.randint(1, len(path))); XM = mask(X); N0 = rng.randrange(1 << V) & ~(1 << y)
        for j in m.slots(y):
            j1 = (j + 1) % V; c0, c1 = m.covers(y, j, N0), m.covers(y, j, N0 ^ XM); k = (j in X) + (j1 in X); res['slot_cases'] += 1
            ok = True
            if k == 0: ok = (c0 == c1) and m.p(y, j, N0) == m.p(y, j, N0 ^ XM)
            elif k == 1:
                ok = not (c0 and c1)
                v, sgnv = (j1, 1) if j in X else (j, -1)      # endpoint outside X; predicted sign +tau_v (v right) / -tau_v (v left); tau_v is the same in both maps
                if c0: ok = ok and m.p(y, j, N0) == sgnv * m.tau(y, v, N0)
                if c1: ok = ok and m.p(y, j, N0 ^ XM) == sgnv * m.tau(y, v, N0) == sgnv * m.tau(y, v, N0 ^ XM)
            else: ok = not (c0 and c1) and m.p(y, j, N0) == m.p(y, j, N0 ^ XM)
            res['slot_bad'] += not ok
print('real maps (each case = max over all 2^V base twists):', res)
