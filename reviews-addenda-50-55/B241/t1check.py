#!/usr/bin/env python3
"""B241: own exact test code for claim T1 (M3 with P' in the plane {first coordinate 0}).
Max convention, chart y = (x1, x2, 1).  All arithmetic in Fractions.
Usage: python3 -I t1check.py MODE n seed [options]
 MODE grid  : P on a parabola (alpha_i = 2iQ, third coord -i^2 Q), tilted by random second coords in [-T, T];
              P' = (0, 2jQ, -j^2 Q); hubs = discs of random radius around random centres (paraboloid picture).
 MODE rand  : P random in a box, P' random in {x1 = 0}, hubs placed just outside K in random directions.
 control    : add  tilt  > 0 to give P' a non-zero first coordinate (P' NOT flat): steps 1-2 must then fail.
"""
import sys, random
from fractions import Fraction as F
from functools import cmp_to_key

def env(lines):
    """upper envelope of lines y = s*x + c, given as list of (s, c, idx). Returns pieces [(idx, xl, xr)] left to right,
    xl = None for -inf, xr = None for +inf."""
    L = sorted(lines, key=lambda t: (t[0], t[1]))
    # keep for each slope the largest intercept
    D = []
    for s, c, i in L:
        if D and D[-1][0] == s:
            D[-1] = (s, c, i)
        else:
            D.append((s, c, i))
    H = []
    def x_int(l1, l2):
        return (l1[1] - l2[1]) / (l2[0] - l1[0])
    for l in D:
        while len(H) >= 2 and x_int(H[-2], l) <= x_int(H[-2], H[-1]):
            H.pop()
        H.append(l)
    pieces = []
    for k, l in enumerate(H):
        xl = None if k == 0 else x_int(H[k - 1], l)
        xr = None if k == len(H) - 1 else x_int(l, H[k + 1])
        pieces.append((l[2], l[0], l[1], xl, xr))
    return pieces

def ev(pieces, x):
    for (i, s, c, xl, xr) in pieces:
        if (xl is None or x >= xl) and (xr is None or x <= xr):
            return s * x + c, i, s
    raise Exception

def zero_interval(bs, bc, pieces):
    """g(x) = bs*x + bc - env(x), concave. Return (L, R) of {g >= 0} (None = infinite) or 'empty'."""
    # breakpoints
    bps = [p[4] for p in pieces[:-1]]
    # slopes of g on pieces
    sl = [bs - p[1] for p in pieces]
    # find max of g: at breakpoint where slope changes from >0 to <=0
    k = 0
    while k < len(pieces) and sl[k] > 0:
        k += 1
    # pieces 0..k-1 rising, k.. falling (slopes strictly decreasing since env slopes increasing)
    if k == 0:
        if sl[0] == 0: return 'degenerate'
        xm = None  # max at -inf
    elif k == len(pieces):
        xm = None
    else:
        xm = bps[k - 1]
    def g(x):
        v, _, _ = ev(pieces, x); return bs * x + bc - v
    # left end
    if xm is None:
        # monotone over the whole line
        if k == 0:  # decreasing everywhere: {g >= 0} = (-inf, R]
            # find root
            for (i, s, c, xl, xr) in pieces:
                # solve bs x + bc = s x + c
                x = (c - bc) / (bs - s)
                if (xl is None or x >= xl) and (xr is None or x <= xr):
                    return (None, x)
            raise Exception
        else:  # increasing everywhere
            for (i, s, c, xl, xr) in pieces:
                x = (c - bc) / (bs - s)
                if (xl is None or x >= xl) and (xr is None or x <= xr):
                    return (x, None)
            raise Exception
    if g(xm) < 0: return 'empty'
    Lx = Rx = None
    for idx, (i, s, c, xl, xr) in enumerate(pieces):
        if bs == s: continue
        x = (c - bc) / (bs - s)
        if (xl is None or x >= xl) and (xr is None or x <= xr):
            if x <= xm and idx < k: Lx = x
            if x >= xm and idx >= k: Rx = x
    if Lx is None or Rx is None:
        raise Exception('root not found')
    return (Lx, Rx)

def lt(a, b):  # a < b with None = -inf for a? use explicit
    return a < b

def line_ends(P, Pp, B, t, alpha_rank):
    """On the horizontal line x2 = t: list of right ends (b, v, cell idx) and left ends."""
    lines = [(p[0], p[1] * t + p[2], i) for i, p in enumerate(P)]
    pieces = env(lines)
    # h_P' at (x1, t): if P' flat it is constant; for the control P' has first coords => envelope in x1 too
    flat = all(q[0] == 0 for q in Pp)
    if flat:
        hpp = max(q[1] * t + q[2] for q in Pp)
        Kpieces = [(i, s, c + hpp, xl, xr) for (i, s, c, xl, xr) in pieces]
        Ppieces = pieces
    else:
        # K = P + P' on the line: envelope of all sums
        lines2 = [(P[i][0] + q[0], (P[i][1] + q[1]) * t + P[i][2] + q[2], (i, k)) for i in range(len(P)) for k, q in enumerate(Pp)]
        Kpieces = env(lines2)
        Ppieces = pieces
    ints = []
    for bi, b in enumerate(B):
        z = zero_interval(b[0], b[1] * t + b[2], Kpieces)
        if z == 'empty': continue
        if z == 'degenerate': raise Exception('degenerate')
        ints.append((bi, z[0], z[1]))
    rights, lefts = [], []
    for (bi, Lx, Rx) in ints:
        if Rx is not None:
            cov = False
            for (bj, L2, R2) in ints:
                if bj == bi: continue
                if (L2 is None or L2 < Rx) and (R2 is None or R2 > Rx): cov = True; break
                if R2 == Rx or L2 == Rx: raise Exception('tie')
            if not cov:
                _, i, _ = ev(Ppieces, Rx)
                rights.append((bi, Rx, i))
        if Lx is not None:
            cov = False
            for (bj, L2, R2) in ints:
                if bj == bi: continue
                if (L2 is None or L2 < Lx) and (R2 is None or R2 > Lx): cov = True; break
            if not cov:
                _, i, _ = ev(Ppieces, Lx)
                lefts.append((bi, Lx, i))
    return rights, lefts

# ---------- exact edge test in R^3 ----------
def sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def cross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
def dot(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

def is_edge(u, v, S):
    d = sub(v, u)
    ax = (1, 0, 0) if abs(d[0]) <= abs(d[1]) and abs(d[0]) <= abs(d[2]) else ((0, 1, 0) if abs(d[1]) <= abs(d[2]) else (0, 0, 1))
    e1 = cross(d, ax); e2 = cross(d, e1)
    V = []
    for w in S:
        if w == u or w == v: continue
        q = cross(sub(w, u), d)
        x, y = dot(q, e1), dot(q, e2)
        if x == 0 and y == 0: return None  # collinear: degenerate
        V.append((x, y))
    if len(V) <= 1: return True
    def half(p): return 0 if (p[1] > 0 or (p[1] == 0 and p[0] > 0)) else 1
    def cmp(p, q):
        hp, hq = half(p), half(q)
        if hp != hq: return hp - hq
        c = p[0] * q[1] - p[1] * q[0]
        return -1 if c > 0 else (1 if c < 0 else 0)
    V.sort(key=cmp_to_key(cmp))
    for k in range(len(V)):
        p, q = V[k], V[(k + 1) % len(V)]
        c = p[0] * q[1] - p[1] * q[0]
        if c < 0: return True
        if c == 0 and p[0] * q[0] + p[1] * q[1] > 0 and len(set(V)) == 1: return True
    return False

def degrees(P):
    deg = [0] * len(P)
    for i in range(len(P)):
        for k in range(i + 1, len(P)):
            if is_edge(P[i], P[k], P):
                deg[i] += 1; deg[k] += 1
    return deg

# ---------- configurations ----------
def make(mode, n, seed, T=5, tilt=0, nb=None, Q=10, rho=None):
    rnd = random.Random(seed)
    a = n; ap = n; N = nb if nb else n
    if mode == 'grid':
        P = [(F(2 * i * Q), F(rnd.randint(-T, T)), F(-i * i * Q)) for i in range(1, a + 1)]
        Pp = [(F(0), F(2 * j * Q), F(-j * j * Q)) for j in range(1, ap + 1)]
        B = []
        for _ in range(N):
            c1 = F(rnd.randint(100, 100 * n), 100) + F(1, 997)
            c2 = F(rnd.randint(100, 100 * n), 100) + F(1, 991)
            rho = F(rnd.randint(150, 450), 100)
            B.append((2 * Q * c1, 2 * Q * c2, Q * (rho * rho - c1 * c1 - c2 * c2) + F(rnd.randint(0, 50), 7)))
    elif mode == 'lattice':
        # P680a-type: discs of equal radius rho on a lattice of centres, spacing 2 rho + 1 (touching allowed to be close)
        P = [(F(2 * i * Q), F(rnd.randint(-T, T)), F(-i * i * Q)) for i in range(1, a + 1)]
        Pp = [(F(0), F(2 * j * Q), F(-j * j * Q)) for j in range(1, ap + 1)]
        rho = (F(rho) if rho else F(max(2, int(n ** 0.5)), 1)) + F(1, 3)
        sp = 2 * rho + 1
        B = []
        x = rho + 1
        while x + rho + 1 <= n:
            y = rho + 1
            while y + rho + 1 <= n:
                c1 = x + F(rnd.randint(1, 99), 1000); c2 = y + F(rnd.randint(1, 99), 1000)
                B.append((2 * Q * c1, 2 * Q * c2, Q * (rho * rho - c1 * c1 - c2 * c2)))
                y += sp
            x += sp
    else:
        P = [(F(rnd.randint(-1000, 1000)), F(rnd.randint(-1000, 1000)), F(rnd.randint(-1000, 1000))) for _ in range(a)]
        Pp = [(F(0), F(rnd.randint(-1000, 1000)), F(rnd.randint(-1000, 1000))) for _ in range(ap)]
        # hubs: direction y random with y3 > 0, put b slightly beyond K in direction y
        B = []
        for _ in range(N):
            y = (F(rnd.randint(-30, 30), 10), F(rnd.randint(-30, 30), 10), F(1))
            hk = max(dot(p, y) for p in P) + max(dot(q, y) for q in Pp)
            base = (F(rnd.randint(-1500, 1500)), F(rnd.randint(-1500, 1500)), F(0))
            # choose third coordinate so that y.b = hk + delta
            delta = F(rnd.randint(1, 400))
            b3 = hk + delta - y[0] * base[0] - y[1] * base[1]
            B.append((base[0] + F(1, 1013), base[1], b3))
    if tilt:
        Pp = [(F(rnd.randint(-tilt, tilt)), q[1], q[2]) for q in Pp]
    return P, Pp, B

def rows_of(Pp):
    lines = [(q[1], q[2], k) for k, q in enumerate(Pp)]
    pcs = env(lines)
    return [(k, xl, xr) for (k, s, c, xl, xr) in pcs]

def run(mode, n, seed, S=24, T=5, tilt=0, nb=None, exact_members=True, tries=200, rho=None):
    P, Pp, B = make(mode, n, seed, T=T, tilt=tilt, nb=nb, rho=rho)
    a, ap, N = len(P), len(Pp), len(B)
    order = sorted(range(a), key=lambda i: P[i][0])
    rank = {i: r + 1 for r, i in enumerate(order)}           # index 1..a by first coordinate
    m = [sum(1 for p in P if p[0] < b[0]) for b in B]
    rows = rows_of(Pp) if tilt == 0 else rows_of([(F(0), q[1], q[2]) for q in Pp])
    stats = dict(lines=0, rights=0, lefts=0, viol_reach_pos=0, viol_sum=0, viol_samem=0, viol_sum_left=0, viol_samem_left=0, maxsum=0)
    # per (b, row): heights where b has a right end, reaches, cells
    pieceinfo = {}
    for (j, lo, hi) in rows:
        if lo is None or hi is None: continue   # top and bottom rows left out (as in step 3)
        hts = [lo + (hi - lo) * F(2 * k + 1, 2 * S) for k in range(S)]
        seen = {}
        for t in hts:
            R, L = line_ends(P, Pp, B, t, rank)
            stats['lines'] += 1; stats['rights'] += len(R); stats['lefts'] += len(L)
            tot = 0; ms = set()
            for (bi, v, i) in R:
                r = rank[i] - m[bi]
                if r < 1: stats['viol_reach_pos'] += 1
                tot += r
                if m[bi] in ms: stats['viol_samem'] += 1
                ms.add(m[bi])
                seen.setdefault(bi, []).append((t, r, i))
            stats['maxsum'] = max(stats['maxsum'], tot)
            if tot > a: stats['viol_sum'] += 1
            totl = 0; msl = set()
            for (bi, v, i) in L:
                r = m[bi] - rank[i] + 1
                if r < 1: stats['viol_reach_pos'] += 1
                totl += r
                if m[bi] in msl: stats['viol_samem_left'] += 1
                msl.add(m[bi])
            if totl > a: stats['viol_sum_left'] += 1
        for bi, lst in seen.items():
            if len(lst) == S:   # b has a (visible) right end at every sampled height of row j: full right piece S(b, j)
                pieceinfo[(bi, j)] = lst
    if tilt:
        return stats, None
    # ---- family on full right pieces: greedy random, keep the best ----
    cands = {key: sorted(set(i for (_, _, i) in lst)) for key, lst in pieceinfo.items()}
    best = []
    rnd = random.Random(seed + 7)
    keys = list(cands)
    for _ in range(tries):
        rnd.shuffle(keys)
        usedpb, usedpj, fam = set(), set(), []
        for (bi, j) in keys:
            opts = [i for i in cands[(bi, j)] if (i, bi) not in usedpb and (i, j) not in usedpj]
            if opts:
                i = rnd.choice(opts)
                usedpb.add((i, bi)); usedpj.add((i, j)); fam.append((bi, j, i))
        if len(fam) > len(best): best = fam
    fam = best
    f = len(fam)
    res = dict(a=a, ap=ap, N=N, pieces=len(pieceinfo), f=f)
    if f == 0:
        return stats, res
    # exact check of the family members
    if exact_members:
        S3 = [tuple(P[i][c] + Pp[k][c] for c in range(3)) for i in range(a) for k in range(ap)] + list(B)
        bad = 0
        for (bi, j, i) in fam:
            u = tuple(P[i][c] + Pp[j][c] for c in range(3))
            e = is_edge(u, B[bi], S3)
            if e is not True: bad += 1
        res['family_not_edges'] = bad
    # step 4: average reach (sampled) of the used pieces
    avg = {}
    for (bi, j, i) in fam:
        lst = pieceinfo[(bi, j)]
        avg[(bi, j)] = F(sum(r for (_, r, _) in lst), len(lst))
    res['sum_avg_reach'] = float(sum(avg.values())); res['aa1'] = a * ap
    R = (2 * a * ap) // f
    res['R'] = R
    kept = [(bi, j, i) for (bi, j, i) in fam if avg[(bi, j)] <= F(2 * a * ap, f)]
    res['kept'] = len(kept)
    # each kept piece has a sampled point with reach in [1, R]
    res['kept_without_IB_point'] = sum(1 for (bi, j, i) in kept if min(r for (_, r, _) in pieceinfo[(bi, j)]) > R)
    deg = degrees(P)
    w = {rank[i]: deg[i] for i in range(a)}
    def d(mm): return sum(w.get(c, 0) for c in range(mm + 1, mm + R + 1))
    res['sum_d_over_6aR'] = float(F(sum(d(mm) for mm in range(a)), 6 * a * R))
    per_b = {}
    for (bi, j, i) in kept: per_b[bi] = per_b.get(bi, 0) + 1
    res['viol_hub'] = sum(1 for bi, k in per_b.items() if k > R + 2 * d(m[bi]))
    res['max_hub_ratio'] = max(F(k, R + 2 * d(m[bi])) for bi, k in per_b.items()).__float__()
    # number of kept members of b with p in I_b, and of the others
    # step 5 for every window length RR (not only R): members of b on full pieces with a point of reach <= RR
    worst = 0
    for RR in range(1, a + 1):
        cnt = {}
        for (bi, j, i) in fam:
            if min(r for (_, r, _) in pieceinfo[(bi, j)]) <= RR: cnt[bi] = cnt.get(bi, 0) + 1
        def dR(mm): return sum(w.get(c, 0) for c in range(mm + 1, mm + RR + 1))
        for bi, k in cnt.items():
            worst = max(worst, float(F(k, RR + 2 * dR(m[bi]))))
    res['step5_worst_ratio_all_R'] = worst
    res['kept_inIb'] = sum(1 for (bi, j, i) in kept if 1 <= rank[i] - m[bi] <= R)
    per_m = {}
    for (bi, j, i) in kept: per_m[m[bi]] = per_m.get(m[bi], 0) + 1
    res['viol_m'] = sum(1 for k in per_m.values() if k > ap)
    # hubs with equal m in one row
    rowm = {}
    viol_rowm = 0
    for (bi, j) in pieceinfo:
        if (j, m[bi]) in rowm: viol_rowm += 1
        rowm[(j, m[bi])] = bi
    res['viol_same_m_row'] = viol_rowm
    bound = (104 * (a * ap) ** 2 * N) ** (1 / 3)
    res['f_over_bound'] = f / bound
    res['kept_over_half_f'] = len(kept) / (f / 2)
    return stats, res

if __name__ == '__main__':
    mode = sys.argv[1]; n = int(sys.argv[2]); seed = int(sys.argv[3])
    opts = dict(x.split('=') for x in sys.argv[4:])
    S = int(opts.get('S', 24)); T = int(opts.get('T', 5)); tilt = int(opts.get('tilt', 0)); nb = int(opts['nb']) if 'nb' in opts else None
    rho = int(opts['rho']) if 'rho' in opts else None
    st, res = run(mode, n, seed, S=S, T=T, tilt=tilt, nb=nb, rho=rho)
    print(mode, n, seed, opts)
    print(' lines', st)
    print(' family', res)
