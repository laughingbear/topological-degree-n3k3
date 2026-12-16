# Independent check: degree of a random vertex map on C(V,4) (Gale facets, orientation from the moment curve, preimage count of a
# random direction u) against the staircase sum of sink signs (+C_j columns) and against the -C_j reading. Also checks the block cut
# of RECORD-P479 0(a): full-window sums equal the window gain of the ordered sub-list, partial columns obey ceil(m/2), cells partitioned.
import numpy as np, itertools, math
rng = np.random.default_rng(7)
def facets(V):
    F = []
    for S in itertools.combinations(range(V), 4):
        ok = True
        for i, j in itertools.combinations([v for v in range(V) if v not in S], 2):
            if sum(1 for s in S if i < s < j) % 2: ok = False; break
        if ok: F.append(S)
    return F
def in_cone(M, u):
    try: c = np.linalg.solve(M.T, u)
    except np.linalg.LinAlgError: return False
    return np.all(c > 0)
def deg_direct(C, Fs, o, u):
    return sum(o[F] * int(np.sign(np.linalg.det(C[list(F)]))) for F in Fs if in_cone(C[list(F)], u))
def sink(chi, G, h0):
    g = chi(G)
    return g if all(chi(G[:i] + (h0,) + G[i+1:]) == -g for i in range(4)) else 0
stats = dict(maps=0, deg_u_indep=0, plusC=0, minusC=0, cut_ok=0, partial_ok=0)
for V in range(9, 21):
    Fs = facets(V); assert len(Fs) == V * (V - 3) // 2
    t = np.arange(V, dtype=float) / V
    P = np.stack([t, t**2, t**3, t**4], 1); z = P.mean(0)
    o = {F: int(np.sign(np.linalg.det(np.stack([P[F[1]] - P[F[0]], P[F[2]] - P[F[0]], P[F[3]] - P[F[0]], z - P[F[0]]])))) for F in Fs}
    for trial in range(25):
        C = rng.standard_normal((V, 4)); stats['maps'] += 1
        ds = [deg_direct(C, Fs, o, rng.standard_normal(4)) for _ in range(3)]
        d0 = deg_direct(C, Fs, o, -C[0] + 1e-9 * rng.standard_normal(4))
        if len(set(ds + [d0])) == 1: stats['deg_u_indep'] += 1
        chiP = lambda tt: int(np.sign(np.linalg.det(C[list(tt)])))
        # staircase with +C_j: points labelled by vertex index directly
        eps = {}
        for i in range(1, V - 3):
            for j in range(i + 2, V - 1):
                eps[i, j] = sink(chiP, (i, i + 1, j, j + 1), 0)
        Splus = sum(eps.values())
        # -C_j reading: column points negated
        D = C.copy()
        def chiM(tt):
            M = np.stack([C[x] if (x <= 0 or x in (i_, i_ + 1)) else -C[x] for x in tt]); return int(np.sign(np.linalg.det(M)))
        Sminus = 0
        for i in range(1, V - 3):
            for j in range(i + 2, V - 1):
                i_ = i; Sminus += sink(chiM, (i, i + 1, j, j + 1), 0)
        # global orientation sign fixed once: compare |.| and sign consistency
        stats.setdefault('pairs', []).append((d0, Splus, Sminus))
        # block cut
        B = (V - 4) // 5; r = (V - 4) % 5; covered = {}
        tot = 0
        for tb in range(B):
            rows = range(5 * tb + 1, 5 * tb + 6)
            sub = [0] + list(range(5 * tb + 1, 5 * tb + 7)) + list(range(5 * tb + 7, V))  # ordered sub-list (heptagon, columns)
            k = V - 5 * tb - 8; assert len(sub) == 7 + k + 1
            chiS = lambda tt: chiP(tuple(sub[x] for x in tt))
            wsum = sum(sink(chiS, (rr, rr + 1, 7 + q - 1, 7 + q), 0) for q in range(1, k + 1) for rr in range(1, 6))
            full = sum(eps[i, j] for i in rows for j in range(5 * tb + 7, V - 1))
            for i in rows:
                for j in range(5 * tb + 7, V - 1): covered[i, j] = covered.get((i, j), 0) + 1
            pok = True; part = 0
            for m in range(1, 5):
                j = 5 * tb + 2 + m; cells = [eps[i, j] for i in range(5 * tb + 1, 5 * tb + m + 1)]
                for i in range(5 * tb + 1, 5 * tb + m + 1): covered[i, j] = covered.get((i, j), 0) + 1
                assert all((i, j) in eps for i in range(5 * tb + 1, 5 * tb + m + 1))
                if sum(cells) > math.ceil(m / 2) or -sum(cells) > math.ceil(m / 2): pok = False
                part += sum(cells)
            tot += full + part
            if wsum == full: stats['cut_ok'] += 1
            if pok: stats['partial_ok'] += 1
        for m in range(1, r + 1):
            j = 5 * B + 2 + m
            for i in range(5 * B + 1, 5 * B + m + 1): covered[i, j] = covered.get((i, j), 0) + 1; tot += eps[i, j]
        assert set(covered) == set(eps) and all(v == 1 for v in covered.values()), V
        assert tot == Splus
pairs = stats.pop('pairs')
sg = set(np.sign(d) * np.sign(s) for d, s, _ in pairs if d != 0)
print(stats)
print('maps with d0 != 0:', sum(1 for d, _, _ in pairs if d), '; sign(deg)*sign(S_plusC) values:', sg)
print('deg == +S_plusC:', sum(d == s for d, s, _ in pairs), ' deg == -S_plusC:', sum(d == -s for d, s, _ in pairs), 'of', len(pairs))
print('deg == +-S_minusC:', sum(abs(d) == abs(m) and (d == m or d == -m) for d, _, m in pairs), 'of', len(pairs))
print('max |deg| seen', max(abs(d) for d, _, _ in pairs))
