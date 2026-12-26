# B393 own builder and direct checker of the four rules (exact fractions).
from fractions import Fraction as F
import sys, time

def build_two(A):
    q = F(1, 64); cs = []
    for a in range(1, A + 1):
        cs.append((('X', a), -F(1, 16**a), -F(1, 256**a) / 1000, F(1, 256**a), F(1, 4**a)))
    for b in range(1, A + 4):
        j = A + 4 - b
        cs.append((('Y', b), 2 * F(1, 16**j), -4 * F(1, 256**j) / 1000, F(1, 256**j), -F(1, 4**j)))
    e = q**A / 100; Lg = F(1000 * 64**A)
    cs.append((('Z', 1), e, -Lg, F(0), F(1)))
    cs.append((('Z', 2), F(0), -Lg - 1, F(0), F(0)))
    cs.append((('Z', 3), -e, -Lg, 32 * q**A, F(-1)))
    mem = []
    for a in range(1, A + 1):
        mem.append(((('X', a), ('Y', A + 4 - a), ('Z', 1)), -12 * q**a))
    mem.append(((('X', A), ('Y', 3), ('Z', 2)), 8 * q**A))
    for a in range(A - 1, 0, -1):
        mem.append(((('X', a), ('Y', A + 2 - a), ('Z', 3)), q**a))
    return cs, mem

def arc(A, jlo, jhi):
    W = 16**5; cs = []
    for a in range(1, A + 1):
        cs.append((('L', a), -F(1, 16**a), -F(1, 256**a), F(1, 256**a), F(1, 4**a)))
    for j in range(jhi, jlo - 1, -1):
        cs.append((('R', j), 2 * F(1, 16**j), -W * F(1, 256**j), F(1, 256**j), -F(1, 4**j)))
    return cs

def far(C, D, tilts):
    cs = []
    for k in range(1, C + 1):
        x = (F(C + 1, 2) - k) / 10**6
        Dk = D + 1 - ((k - F(C + 1, 2)) / C) ** 2
        al, be = tilts[k - 1]
        cs.append((('Z', k), x, -Dk, -Dk * al, -Dk * be))
    return cs

def build_bottom(A):
    D = F(10**12)
    tilts = [(F(0), F(0)), (F(-768), F(12)), (F(-192 * 64**(A + 1)), F(64**(A + 1)))]
    cs = arc(A, 3, A + 4) + far(3, D, tilts)
    mem = []
    for a in range(A - 1, 0, -1):
        mem.append(((('L', a), ('R', a + 2), ('Z', 1)), F(1, 64**a)))
    mem.append(((('L', 1), ('R', 4), ('Z', 2)), F(128)))
    for a in range(1, A + 1):
        mem.append(((('L', a), ('R', a + 4), ('Z', 3)), F(192) / (1 - F(64)**(a - A - 1))))
    return cs, mem

def three_tilts(A):
    return [(F(0), -F(1, 10**9)), (F(0), F(0)), (-F(32, 64**A) / 10**9, F(1, 10**9)),
            (-F(3, 50), F(3)), (-F(64**(A + 1), 25), F(64**(A + 1)))]

def three_members(A, sh=0):
    mem = []
    for a in range(1, A + 1):
        mem.append(((('L', a), ('R', a), ('Z', 1 + sh)), -12 * F(1, 64**a)))
    mem.append(((('L', A), ('R', A + 1), ('Z', 2 + sh)), 8 * F(1, 64**A)))
    for a in range(A - 1, 0, -1):
        mem.append(((('L', a), ('R', a + 2), ('Z', 3 + sh)), F(1, 64**a)))
    mem.append(((('L', 1), ('R', 4), ('Z', 4 + sh)), F(3, 100)))
    for a in range(1, A + 1):
        mem.append(((('L', a), ('R', a + 4), ('Z', 5 + sh)), F(1, 25) + F(64)**(a - A - 2)))
    return mem

def build_three(A):
    D = F(10**12 * 64**A)
    cs = arc(A, 1, A + 5) + far(5, D, three_tilts(A))
    return cs, three_members(A)

def build_four(A):
    D = F(10**12 * 64**A)
    tilts = [(-F(64**A, 4), -F(64**A))] + three_tilts(A)
    cs = arc(A, 1, A + 5) + far(6, D, tilts)
    mem = []
    for a in range(A - 1, 0, -1):
        mem.append(((('L', a + 1), ('R', a), ('Z', 1)), -F(1, 4) - F(64)**(a - A) / 2500000))
    return cs, mem + three_members(A, 1)

BUILD = {'two': build_two, 'bottom': build_bottom, 'three': build_three, 'four': build_four}

def check(cs, mem):
    """returns dict of the four claims"""
    n = len(cs); res = {}
    # 1 strictly convex position in the listed cyclic order
    sign = None; ok = True
    for i in range(n):
        p = cs[i]; r = cs[(i + 1) % n]
        dx = r[1] - p[1]; dy = r[2] - p[2]
        for k in range(n):
            if k == i or k == (i + 1) % n: continue
            cr = dx * (cs[k][2] - p[2]) - dy * (cs[k][1] - p[1])
            sg = (cr > 0) - (cr < 0)
            if sg == 0: ok = False
            if sign is None: sign = sg
            elif sg != sign: ok = False
    res['convex'] = ok; res['orient'] = sign
    # 2 times
    ts = [t for _, t in mem]
    res['times'] = all(ts[i] < ts[i + 1] for i in range(len(ts) - 1))
    # 3 lower faces
    idx = {c[0]: i for i, c in enumerate(cs)}
    bad = []
    minrel = None
    for tri, th in mem:
        P = []
        for nm in tri:
            c = cs[idx[nm]]; P.append((c[1], c[2], c[3] + th * c[4]))
        ux, uy, uz = (P[1][i] - P[0][i] for i in range(3))
        vx, vy, vz = (P[2][i] - P[0][i] for i in range(3))
        nx = uy * vz - uz * vy; ny = uz * vx - ux * vz; nz = ux * vy - uy * vx
        if nz == 0: bad.append((tri, 'degenerate')); continue
        good = True
        for c in cs:
            if c[0] in tri: continue
            H = c[3] + th * c[4]
            mg = (nx * (c[1] - P[0][0]) + ny * (c[2] - P[0][1]) + nz * (H - P[0][2])) / nz
            if mg <= 0: good = False; bad.append((tri, c[0]))
        # (no summary statistic kept; margins are tested exactly)
    res['faces_bad'] = bad
    # 4 pairs
    pb = 0
    for i in range(len(mem)):
        for j in range(i + 1, len(mem)):
            if len(set(mem[i][0]) & set(mem[j][0])) >= 2: pb += 1
    res['pairs_bad'] = pb
    used = set(x for tri, _ in mem for x in tri)
    res['n'] = n; res['m'] = len(mem); res['unused'] = [c[0] for c in cs if c[0] not in used]
    return res

if __name__ == '__main__':
    As = [int(x) for x in sys.argv[1:]] or [1, 2, 3, 5, 8, 13, 21, 40]
    for name in ['two', 'bottom', 'three', 'four']:
        for A in As:
            t0 = time.time()
            cs, mem = BUILD[name](A)
            r = check(cs, mem)
            ok = r['convex'] and r['times'] and not r['faces_bad'] and r['pairs_bad'] == 0
            print(name, 'A=%d' % A, 'corners', r['n'], 'members', r['m'], 'convex', r['convex'], 'orient', r['orient'],
                  'times', r['times'], 'faces_failed', len(set(b[0] for b in r['faces_bad'])), 'pairs_bad', r['pairs_bad'],
                  'unused', r['unused'], 'PASS' if ok else 'FAIL', '%.1fs' % (time.time() - t0))
            if r['faces_bad']:
                print('   first failures:', r['faces_bad'][:4])
            sys.stdout.flush()
