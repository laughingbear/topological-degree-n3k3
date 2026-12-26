# Items 1 and 2: dictionary and "members are faces" on random real examples, exact arithmetic.
import sys, itertools, random
from lib import *
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
tot = dict(cases=0, signs=0, bad=0, tri=0, tri_bad=0, M_checks=0, M_bad=0, inside_all=0, faces=0, five_pairs=0, five_bad=0)
for it in range(N):
    m = rng.choice([6, 7, 8, 9]) if it % 10 else 9
    P = rand_polygon(m, rng)
    s = [rng.randint(-10**4, 10**4) for _ in range(m)]; d = [rng.randint(-10**4, 10**4) for _ in range(m)]
    T = {}; D = {}; okk = True
    for Q in itertools.combinations(range(m), 4):
        fs, fd = F(P, Q, s), F(P, Q, d)
        if fd == 0: okk = False; break
        T[Q] = -fs/fd; D[Q] = sgn(fd)
    if not okk or len(set(T.values())) < len(T): continue
    ts = sorted(T.values())
    mode = it % 3
    if mode == 0: th0, th1 = ts[0] - 1, ts[-1] + 1            # all changes inside
    else:
        a, b = sorted(rng.sample(range(len(ts) - 1), 2)); th0 = (ts[a] + ts[a+1]) / 2; th1 = (ts[b] + ts[b+1]) / 2
        if th0 == th1: continue
    h0 = [s[i] + th0*d[i] for i in range(m)]; h1 = [s[i] + th1*d[i] for i in range(m)]
    rows = [[1, P[i][0], P[i][1], h0[i], h1[i]] for i in range(m)] + [[0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
    real = {t: sgn(det([rows[i] for i in t])) for t in itertools.combinations(range(m+2), 5)}
    assert 0 not in real.values()
    mine = translate(m, T, D, th0, th1)
    tot['cases'] += 1; tot['signs'] += len(real); tot['bad'] += sum(real[t] != mine[t] for t in real)
    if mode == 0:
        tot['inside_all'] += 1
        mine2 = translate(m, T, D); assert mine2 == mine
    # every pair of quadruples of a five-set gives the same sign
    for Pt in itertools.combinations(range(m), 5):
        for ia, ib in itertools.permutations(range(5), 2):
            tot['five_pairs'] += 1; tot['five_bad'] += five_sign(Pt, ia, ib, T, D) != real[Pt]
    # rule M against direct geometry, and face test
    cuts = [x for x in ts if th0 < x < th1]; pts = [th0] + cuts + [th1]; samples = [(pts[i] + pts[i+1]) / 2 for i in range(len(pts) - 1)]
    for Ft in itertools.combinations(range(m), 3):
        lower_some = False
        for th in samples:
            h = [s[i] + th*d[i] for i in range(m)]
            # direct: all other corners strictly above the plane through the lifted triangle
            base = det([[1, P[i][0], P[i][1]] for i in Ft])
            direct = (it % 4 != 0) or all(sgn(det([[1, P[i][0], P[i][1], h[i]] for i in Ft + (w,)])) * sgn(base) > 0 for w in range(m) if w not in Ft)
            byM = True
            for w in range(m):
                if w in Ft: continue
                Q, st = need_state(Ft, w)
                if D[Q] * sgn(th - T[Q]) != st: byM = False
            if it % 4 == 0: tot['M_checks'] += 1; tot['M_bad'] += direct != byM
            else: direct = byM
            lower_some |= direct
        f = is_face_om(real, m+2, Ft)
        tot['tri'] += 1; tot['tri_bad'] += f != lower_some; tot['faces'] += f
    if tot['cases'] % 25 == 0: print(sys.argv[1], tot, flush=True)
print(sys.argv[1], 'FINAL', tot)
