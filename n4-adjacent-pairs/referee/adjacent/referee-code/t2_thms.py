# Theorem P', Theorem A, Theorem Q with its identity and steps (i),(ii): every twist of every map is used as base map
import random, sys, itertools, time, collections
from core import *
from beta_own import beta_dp
from shapes import *
rng = random.Random(int(sys.argv[1])); budget = float(sys.argv[2]); Vs = [int(v) for v in sys.argv[3].split(',')]
R = collections.Counter(); best = collections.defaultdict(lambda: -99)
t0 = time.time(); it = 0
def sig_arr(T, y, j):    # sigma_j = s{y,y+1,j,j+1} in every twisted map
    V = T.V; return T.sarr((y, (y + 1) % V, j, (j + 1) % V))
while time.time() - t0 < budget:
    V = Vs[it % len(Vs)]; it += 1; b = (V - 3) // 2
    m = gen(V, rng); T = Tab(m); W, S, Ns = T.W, T.S, T.Ns; R['maps'] += 1
    assert T.a1_consistent()
    # ---- Theorem P' for every U (sampled for V >= 12)
    Us = range(1, 1 << V) if V <= 11 else [rng.randrange(1, 1 << V) for _ in range(400)]
    for UM in Us:
        U = bits(UM); mx = int(np.abs(S[Ns ^ UM] - S).max())
        G = sum(beta_dp(V, tuple(sorted((x - y) % V for x in U if x != y))) for y in U)
        R["P'_cases"] += 1; R["P'_eq"] += 2 * mx == G or 2 * mx == G - 1
        if 2 * mx > G: R["P'_FAIL"] += 1; print("P' FAILS", V, U, mx, G, m.C)
    # ---- adjacent pairs
    for y in range(V):
        x = (y + 1) % V; mx = int(np.abs(S[Ns ^ mask((y, x))] - S).max()); R[f'A_cases_V{V}'] += 1
        best[('A', V)] = max(best[('A', V)], mx)
        lim = 2 * b - 2 if V % 2 else 2 * b - 1
        R[f'A_eq_V{V}'] += mx == lim
        if mx > lim: R[f'A_FAIL_V{V}'] += 1; R[f'A_FAIL_V{V}_max'] = max(R[f'A_FAIL_V{V}_max'], mx)
        # identities in the proof (scalar, two random base twists)
        if V >= 6:
            for _ in range(2):
                N = rng.randrange(1 << V) & ~mask((y, x)); slots_y = m.slots(y); slots_x = m.slots(x)
                Jy = [j for j in slots_y if m.q(y, j, N) == m.tau(y, (j + 1) % V, N) == -m.tau(y, j, N)]
                Jx = [j for j in slots_x if m.p(x, j, N) == m.tau(x, (j + 1) % V, N) == -m.tau(x, j, N)]
                wy, wyx, wx, wxy = m.w(y, N), m.w(y, N ^ 1 << x), m.w(x, N), m.w(x, N ^ 1 << y)
                ok = (wy + wyx == sum(m.p(y, j, N) for j in Jy) and wy - wyx == sum(m.q(y, j, N) for j in Jy)
                      and wx + wxy == sum(m.q(x, j, N) for j in Jx) and wx - wxy == sum(m.p(x, j, N) for j in Jx)
                      and wy - wyx == wx - wxy and wy + wxy == wx + wyx
                      and all(m.q(y, j, N) == m.p(x, j, N) for j in slots_y if j in slots_x)
                      and all(m.q(y, (j + 1) % V, N) == -m.q(y, j, N) for j in Jy if (j + 1) % V in Jy)
                      and all(m.p(x, (j + 1) % V, N) == -m.p(x, j, N) for j in Jx if (j + 1) % V in Jx))
                R['A_ident'] += 1; R['A_ident_BAD'] += not ok
    # ---- Theorem Q
    ys = range(V) if V <= 11 else rng.sample(range(V), 3)
    for y in ys:
        x = (y + 1) % V
        for Z in q_shapes(V, y):
            k = len(Z); h = k + 2; U = (y, x) + Z; UM = mask(U); ZM = mask(Z)
            Sarr = S[Ns ^ UM] - S; mx = int(np.abs(Sarr).max()); bound2 = h * (V - 2 - h)
            R['Q_cases'] += 1; R['Q_eq'] += 2 * mx >= bound2 - 1; best[('Q', V, k)] = max(best[('Q', V, k)], 2 * mx - bound2)
            R['Q_touch_ends'] += ((y + 4) % V in Z) or ((y - 3) % V in Z); R['Q_dist2_inside_Z'] += any((z + 2) % V in Z for z in Z)
            if 2 * mx > bound2: R['Q_FAIL'] += 1; print('THEOREM Q FAILS', V, U, mx, m.C)
            if k == 0: continue
            # identity 4S = Q_y + Q_x + 2 sum B_z   (ordering z_1..z_k = Z as listed), as arrays over all base twists
            Qy = W[y] + W[y][Ns ^ (1 << x)] + W[y][Ns ^ ZM] + W[y][Ns ^ ZM ^ (1 << x)]
            Qx = W[x] + W[x][Ns ^ (1 << y)] + W[x][Ns ^ ZM] + W[x][Ns ^ ZM ^ (1 << y)]
            tot = Qy + Qx
            for i, z in enumerate(Z):
                after = mask(Z[i + 1:]); tot = tot + 2 * (W[z][Ns ^ after] + W[z][Ns ^ after ^ UM ^ (1 << z)])
            R['Q_identity'] += 1
            if not np.array_equal(tot, 4 * Sarr): R['Q_identity_BAD'] += 1
            # steps; sigma evaluated in each base twist
            sm = {z: sig_arr(T, y, (z - 1) % V) for z in Z}; sz = {z: sig_arr(T, y, z) for z in Z}
            same = sum((sm[z] == sz[z]).astype(np.int16) for z in Z)
            lim = 2 * (V - 4 - 2 * k) + 2 * k - same
            for nm, Qa in (('y', Qy), ('x', Qx)):
                R['i_cases'] += 1; R['i_eq'] += bool((np.abs(Qa) == lim).any())
                if (np.abs(Qa) > lim).any(): R['i_FAIL'] += 1; print('STEP (i) FAILS', V, U, nm, m.C)
            for z in Z:
                Bz = W[z] + W[z][Ns ^ UM ^ (1 << z)]; limz = V - 3 - k - (sm[z] != sz[z]).astype(np.int16)
                R['ii_cases'] += 1; R['ii_eq'] += bool((np.abs(Bz) == limz).any())
                if (np.abs(Bz) > limz).any(): R['ii_FAIL'] += 1; print('STEP (ii) FAILS', V, U, z, m.C)
print({k: R[k] for k in sorted(R)})
print('max |S| over adjacent pairs per V:', {k[1]: v for k, v in sorted(best.items()) if k[0] == 'A'})
print('Theorem Q: max of 2|S| - h(V-2-h) per (V,k) (must be <= 0):', {k[1:]: v for k, v in sorted(best.items()) if k[0] == 'Q'})
