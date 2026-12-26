# Cold reader B387. Own exact program, written from the TEXT of section 2 of
# step5/cp-bottom-build/REPORT.md only. Python fractions throughout.
import sys, json, time
from fractions import Fraction as F
from itertools import combinations


def arc(A, jlo, jhi):
    """corner name -> (x, y, s, d) for L_1..L_A and R_jlo..R_jhi"""
    P = {}
    for a in range(1, A + 1):
        P[('L', a)] = (-F(1, 16 ** a), -F(1, 256 ** a), F(1, 256 ** a), F(1, 4 ** a))
    for j in range(jlo, jhi + 1):
        P[('R', j)] = (F(2, 16 ** j), -F(16 ** 5, 256 ** j), F(1, 256 ** j), -F(1, 4 ** j))
    return P


def far(P, tilts, D):
    """tilts = list of (alpha, beta), f = alpha + beta*theta; Z_k, k = 1..C"""
    C = len(tilts)
    for k in range(1, C + 1):
        al, be = tilts[k - 1]
        x = (F(C + 1, 2) - k) / 10 ** 6
        Dk = D + 1 - ((k - F(C + 1, 2)) / C) ** 2
        P[('Z', k)] = (x, -Dk, -Dk * al, -Dk * be)
    return C


def order(A, jlo, jhi, C):
    return ([('L', a) for a in range(1, A + 1)]
            + [('R', j) for j in range(jhi, jlo - 1, -1)]
            + [('Z', k) for k in range(1, C + 1)])


def bottom(A):
    P = arc(A, 3, A + 4)
    tilts = [(F(0), F(0)), (F(-12 * 64), F(12)), (F(-192 * 64 ** (A + 1)), F(64 ** (A + 1)))]
    C = far(P, tilts, F(10 ** 12))
    M = []
    for a in range(A - 1, 0, -1):
        M.append(((('L', a), ('R', a + 2), ('Z', 1)), F(1, 64 ** a)))
    M.append(((('L', 1), ('R', 4), ('Z', 2)), F(128)))
    for a in range(1, A + 1):
        M.append(((('L', a), ('R', a + 4), ('Z', 3)), F(192) / (1 - F(64) ** (a - A - 1))))
    return P, order(A, 3, A + 4, C), M, 2 * A, 2 * A + 5


def three_tilts(A):
    return [(F(0), -F(1, 10 ** 9)), (F(0), F(0)),
            (-F(32, 64 ** A) / 10 ** 9, F(1, 10 ** 9)),
            (-F(3, 50), F(3)),
            (-F(64 ** (A + 1), 25), F(64 ** (A + 1)))]


def three_members(A, off):
    M = []
    for a in range(1, A + 1):
        M.append(((('L', a), ('R', a), ('Z', 1 + off)), -F(12, 64 ** a)))
    M.append(((('L', A), ('R', A + 1), ('Z', 2 + off)), F(8, 64 ** A)))
    for a in range(A - 1, 0, -1):
        M.append(((('L', a), ('R', a + 2), ('Z', 3 + off)), F(1, 64 ** a)))
    M.append(((('L', 1), ('R', 4), ('Z', 4 + off)), F(3, 100)))
    for a in range(1, A + 1):
        M.append(((('L', a), ('R', a + 4), ('Z', 5 + off)), F(1, 25) + F(64) ** (a - A - 2)))
    return M


def three(A):
    P = arc(A, 1, A + 5)
    C = far(P, three_tilts(A), F(10 ** 12 * 64 ** A))
    return P, order(A, 1, A + 5, C), three_members(A, 0), 3 * A + 1, 2 * A + 10


def four(A):
    P = arc(A, 1, A + 5)
    tilts = [(-F(64 ** A, 4), -F(64 ** A))] + three_tilts(A)
    C = far(P, tilts, F(10 ** 12 * 64 ** A))
    M = []
    for a in range(A - 1, 0, -1):
        M.append(((('L', a + 1), ('R', a), ('Z', 1)), -F(1, 4) - F(64) ** (a - A) / 2500000))
    M += three_members(A, 1)
    return P, order(A, 1, A + 5, C), M, 4 * A, 2 * A + 11


def o2(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def check(name, A, build, verbose=True):
    P, cyc, M, cnt, ccnt = build(A)
    res = {}
    # (e) counts
    used = set(c for tri, _ in M for c in tri)
    res['members'] = len(M)
    res['corners'] = len(P)
    res['count_ok'] = (len(M) == cnt and len(P) == ccnt and len(cyc) == len(P) and set(cyc) == set(P))
    res['all_corners_used'] = (used == set(P))
    res['distinct_members'] = len(set(frozenset(t) for t, _ in M)) == len(M)
    # (a) strictly convex in the stated cyclic order: ALL triples have the same strict orientation
    pts = [P[c] for c in cyc]
    signs = set()
    for i, j, k in combinations(range(len(pts)), 3):
        v = o2(pts[i], pts[j], pts[k])
        signs.add((v > 0) - (v < 0))
        if len(signs) > 1:
            break
    res['convex_ok'] = (len(signs) == 1 and 0 not in signs)
    res['orientation'] = sorted(signs)
    # (b) times strictly increasing
    ts = [t for _, t in M]
    res['times_ok'] = all(ts[i] < ts[i + 1] for i in range(len(ts) - 1))
    res['times_in_0_1'] = all(0 < t < 1 for t in ts)
    res['tmin'] = float(ts[0]); res['tmax'] = float(ts[-1])
    # (c) lower face at its time
    bad = []
    minmargin = None
    for tri, th in M:
        h = {c: P[c][2] + th * P[c][3] for c in P}
        p1, p2, p3 = (P[c] for c in tri)
        h1, h2, h3 = (h[c] for c in tri)
        o = o2(p1, p2, p3)
        assert o != 0
        ux, uy, uz = p2[0] - p1[0], p2[1] - p1[1], h2 - h1
        vx, vy, vz = p3[0] - p1[0], p3[1] - p1[1], h3 - h1
        nx, ny, nz = uy * vz - uz * vy, uz * vx - ux * vz, ux * vy - uy * vx  # nz == o
        for c in P:
            if c in tri:
                continue
            q = P[c]
            det = nx * (q[0] - p1[0]) + ny * (q[1] - p1[1]) + nz * (h[c] - h1)
            gap = det / o  # = height of c minus plane at c
            if gap <= 0:
                bad.append((tri, c, float(gap)))
    res['lower_ok'] = (len(bad) == 0)
    res['lower_bad'] = bad[:6]
    res['n_bad'] = len(bad)
    # (d) no two members share two corners
    sh = [(M[i][0], M[j][0]) for i in range(len(M)) for j in range(i + 1, len(M))
          if len(set(M[i][0]) & set(M[j][0])) >= 2]
    res['share_ok'] = (len(sh) == 0)
    res['share_bad'] = sh[:4]
    ok = all(res[k] for k in ('count_ok', 'convex_ok', 'times_ok', 'lower_ok', 'share_ok', 'distinct_members'))
    res['ALL'] = ok
    if verbose:
        print(f"{name:7s} A={A:3d} corners={res['corners']:3d} members={res['members']:3d} "
              f"count={res['count_ok']} convex={res['convex_ok']} times={res['times_ok']} "
              f"lower={res['lower_ok']}(bad {res['n_bad']}) share={res['share_ok']} "
              f"used_all={res['all_corners_used']} in(0,1)={res['times_in_0_1']} "
              f"t=[{res['tmin']:.4g},{res['tmax']:.4g}]  => {'PASS' if ok else 'FAIL'}", flush=True)
        if bad:
            print('    first failures:', bad[:4])
        if sh:
            print('    shared pairs:', sh[:4])
    return res


if __name__ == '__main__':
    sizes = [int(x) for x in sys.argv[1:]] or [2, 3, 4, 5, 6, 8, 12, 16, 24]
    out = {}
    for name, build in (('bottom', bottom), ('three', three), ('four', four)):
        for A in sizes:
            t0 = time.time()
            r = check(name, A, build)
            r['seconds'] = round(time.time() - t0, 2)
            r['lower_bad'] = [str(b) for b in r['lower_bad']]
            r['share_bad'] = [str(b) for b in r['share_bad']]
            out[f'{name}_{A}'] = r
    tag = '_'.join(map(str, sizes))
    json.dump(out, open(f'/home/claude/blitz-D-2026-12-26/readers/B387/own_results_{tag}.json', 'w'), indent=1)
