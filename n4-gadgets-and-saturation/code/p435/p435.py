"""P435 (Opus 5.5): spot check of Fable's P433 with own code (lib420, b422, p432.free_test from math-lab/p432/p432).
usage: python p435.py a|b|c    (see prereg11 P435 entry, 13:44 PT 2026-12-13)"""
import sys, itertools, json, time
from fractions import Fraction as Fr
sys.path.insert(0, '/mnt/user-data/folders/math-lab/p432/p432'); sys.path.insert(0, '/mnt/user-data/folders/math-lab/p432/p432/p420')
import lib420, b422, p432
from pysat.solvers import Solver
def C3(c): return c * (c - 1) * (c - 2) // 6
def C2(b): return b * (b - 1) // 2
def norm(N, m):                                   # global sign so that chi(012) = +
    if m & 1: m ^= (1 << C3(N)) - 1
    return m
def gp_ok(N, m):
    e = b422.Enc(N); val = {v: not ((m >> (C3(c) + C2(b) + a)) & 1) for (a, b, c), v in e.x.items()}
    return all(any((l > 0) == val[abs(l)] for l in cl) for cl in e.cl if all(abs(l) in val for l in cl))
def table(N, m):
    pos, H, cells = lib420.structure(lib420.Chi(N, m))
    return sorted((S[1], S[3]) for S in H)
def degrees(N, T):
    n = N - 1; c = [0] * (n + 1)
    for i, j in T: c[i] += 1; c[j] += 1
    return c[1:]
mode = sys.argv[1]
if mode == 'a':
    CASES = [('FB', 11, '0x152ada56cb51aca6954ae556ab5149a572b512b0aa', 15, (9, 9)), ('FB', 11, '0xad4aab554ae5355aab51aa556ae554a8aa3371118', 18, (9, 9)),
             ('FB', 12, '0x5694ab4b5269a2aa45f42e966fa0bd1699f42e951b1b174951cb91c', 18, (10, 10)),
             ('FB', 13, '0x34addb6a15d4529525292bd4575a95acdb19c537544e62aaaab2bcd58c1d55daa93ab6c6', 21, (11, 11)),
             ('DEG1 i=1', 7, '0x34ae306e2', 5, (5, 3)), ('DEG2', 7, '0x2873e308a', 6, None), ('DEG1 i=2', 8, '0x6b3599d4caccda', 7, None)]
    for tag, N, h, Uc, ab in CASES:
        m = int(h, 16); assert m < (1 << C3(N)), 'mask too long'; mn = norm(N, m); T = table(N, m); c = degrees(N, T); n = N - 1
        st, U, _ = p432.free_test(N, m)
        print(json.dumps(dict(tag=tag, N=N, mask=h, chi012_flipped=mn != m, gp_ok=gp_ok(N, mn), U=len(T), U_claimed=Uc, deg=c, aL=c[0] + c[1], aR=c[-1] + c[-2],
                              aLaR_claimed=ab, n_minus_1=n - 1, B=lib420.Bn(n), free_test=st)), flush=True)
elif mode == 'b':
    sat = {}
    for f in ('p431_sat8.jsonl',):
        pass
    for N in range(6, 15, 2):
        k = (N - 2) // 2; n = N - 1; masks = []
        for t in range(k):
            order = list(range(0, 2 * t + 1)) + list(range(n, 2 * t, -1)); x = {lab: p for p, lab in enumerate(order)}
            g = [[(-1) ** i * v for v in (1, x[i], x[i] ** 2)] for i in range(N)]
            m = 0
            for a, b, c in itertools.combinations(range(N), 3):
                A, Bv, Cv = g[a], g[b], g[c]
                d = A[0] * (Bv[1] * Cv[2] - Bv[2] * Cv[1]) - A[1] * (Bv[0] * Cv[2] - Bv[2] * Cv[0]) + A[2] * (Bv[0] * Cv[1] - Bv[1] * Cv[0])
                assert d != 0
                if d < 0: m |= 1 << (C3(c) + C2(b) + a)
            T = set(table(N, m))
            exp = {(i, j) for i in range(1, N) for j in range(i + 2, N) if ((j - i) % 2 == 0) != (i <= 2 * t and j >= 2 * t + 2)}
            t0 = time.time(); st, U, _ = p432.free_test(N, m); masks.append(norm(N, m))
            print(json.dumps(dict(N=N, t=t, U=len(T), k2=k * k, table_ok=T == exp, gp_ok=gp_ok(N, norm(N, m)), free_test=st, sec=round(time.time() - t0, 1), mask=hex(norm(N, m)))), flush=True)
        print(json.dumps(dict(N=N, distinct=len(set(masks)) == k)), flush=True)
elif mode == 'c':
    G = {'H1': [(1,3),(1,4),(1,5),(1,6),(2,6),(3,6)], 'H2': [(1,3),(1,4),(1,6),(2,5),(2,6),(3,6)], 'H3': [(1,3),(1,4),(1,6),(2,6),(3,5),(3,6)],
         'H4': [(1,3),(1,5),(1,6),(2,4),(2,6),(3,5)], "H1'": [(1,4),(1,5),(1,6),(2,6),(3,6),(4,6)], "H2'": [(1,4),(1,5),(1,6),(2,5),(3,6),(4,6)],
         "H3'": [(1,4),(1,5),(1,6),(2,4),(3,6),(4,6)], "H4'": [(1,5),(1,6),(2,4),(2,6),(3,5),(4,6)]}
    N = 7; e = b422.Enc(N); xs = list(e.x.values())
    for name, prs in G.items():
        cnt = 0; worst = Fr(-99); t0 = time.time()
        with Solver(name='cadical195', bootstrap_with=e.cl + [[e.y[p]] for p in prs]) as s:
            while s.solve():
                mdl = s.get_model(); m = e.mask(mdl); cnt += 1
                pos, H, cells = lib420.structure(lib420.Chi(N, m)); R = lib420.rows_of(cells)
                Hs = {S: H[S] for S in H if (S[1], S[3]) in prs}; assert len(Hs) == 6
                ub, fl = lib420.lp_bound(N, pos, Hs, cells, R); worst = max(worst, ub)
                s.add_clause([-v if mdl[v - 1] > 0 else v for v in xs])
        print(json.dumps(dict(gadget=name, chirotopes_chi012_plus=cnt, max_exact_dual_bound=str(worst), ok=worst <= 4, sec=round(time.time() - t0, 1))), flush=True)
