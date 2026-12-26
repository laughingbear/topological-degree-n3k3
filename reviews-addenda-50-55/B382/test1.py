# TEST 1: random points, placing divisions for random orders, every line of the proof checked exactly
import sys, random, itertools, math
from geo import *
rng = random.Random(382)
rows = []
tot_tri = tot_i_checks = 0
fail = 0
bbchecks = 0
for n in range(8, 15):
    reps = 40 if n <= 11 else 20
    done = 0; skipped = 0
    stats = []
    while done < reps:
        P = rand_points(n, 60, rng)
        rng.shuffle(P)
        r = placing(P)
        if r is None:
            skipped += 1; continue
        tets, hull = r
        assert check_triangulation(P, tets), "not a division"
        tris = triangles_of(tets)
        tot_tri += len(tris)
        # prefix hulls by brute force
        H = {i: brute_hull(P, range(i)) for i in range(1, n + 1)}
        # chain hypothesis: tetrahedra inside V_i fill conv(V_i), for |V_i| >= 4
        for i in range(4, n + 1):
            assert sum(abs(orient(P, *t)) for t in tets if max(t) < i) == vol6_hull(P, range(i)), "chain fails"
        # line (i): triangle abc, a,b in V_i, c not in V_i  =>  ab an edge of conv(V_i)
        for (a, b, c) in tris:            # sorted, so c is the last corner
            for i in range(b + 1, c + 1):  # V_i = {0..i-1} contains a,b and not c
                tot_i_checks += 1
                if frozenset((a, b)) not in H[i][1]:
                    fail += 1
        # line (ii): for each pair the set of i is an unbroken run starting where both are present
        for a, b in itertools.combinations(range(n), 2):
            run = [frozenset((a, b)) in H[i][1] for i in range(b + 1, n + 1)]
            assert all(run[j] or not run[j + 1] for j in range(len(run) - 1)), "run broken"
        N, mem = max_family(tris)
        if len(tris) <= 60 and bbchecks < 60:
            assert max_family_bb(tris) == N; bbchecks += 1
        # counts: M_c = members with top corner c; incidences
        E = sum(len(H[i][1]) for i in range(1, n))          # sum over t=1..n-1 of number of edges of conv(V_t)
        M = [0] * n
        inc = 0
        for (a, b, c) in mem:
            M[c] += 1; inc += c - b
        assert inc <= E
        assert sum(m * (m + 1) // 2 for m in M) <= inc
        for K in range(1, n):
            nB1 = sum(1 for (a, b, c) in mem if c - b <= K)
            nB2 = len(mem) - nB1
            assert nB1 <= n * K and nB2 * (K + 1) <= E
        assert N * N <= 2 * n * E and N * N < 3 * n ** 3
        stats.append((N, len(tets), len(tris), E, max(M)))
        done += 1
    Ns = [s[0] for s in stats]
    rows.append((n, reps, skipped, min(Ns), sum(Ns) / len(Ns), max(Ns), n * (n - 1) // 6, math.sqrt(3) * n ** 1.5, 2.5 * n ** 1.5 + n,
                 max(s[1] for s in stats), max(s[4] for s in stats)))
print("line (i) checks:", tot_i_checks, "failures:", fail, "| triangles seen:", tot_tri, "| B&B cross-checks of the integer program:", bbchecks)
print("n reps skipped(orders with a point inside) Nmin Nmean Nmax n(n-1)/6 sqrt3*n^1.5 2.5n^1.5+n maxTets maxM_c")
for r in rows:
    print("%2d %3d %5d   %2d %5.2f %2d   %3d  %6.1f %6.1f  %3d %d" % r)
