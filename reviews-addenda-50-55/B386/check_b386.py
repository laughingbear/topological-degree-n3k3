#!/usr/bin/env python3
"""B386 cold reader: own exact check of the RULE of REPORT2 section 1 (exact fractions only).
Written before reading any program of the author.
Parts:
  A  direct check of the rule for the listed A (convex position, times, lower faces, pairs)
  B  same members with two heights s', t' and theta' in (0,1)
  C  certificates used by my proof for all A (quartic polynomials at w = 4^(-c), tails)
  D  the time windows quoted in section 2 (line picture)
  E  identity used in the proof, tested against the true configuration
  F  controls that must fail
  G  line statement of section 3 (one interval): random exact test
  H  true configuration, small A: when is X_a in a lower face with a far corner (sampled times)
"""
from fractions import Fraction as F
from itertools import combinations
import random, sys, time

q = F(1, 64)

def build(A):
    pts = []  # (name, x, y, s, d)
    for a in range(1, A + 1):
        pts.append((('X', a), -F(1, 16 ** a), -F(1, 16 ** (2 * a)) / 1000, F(1, 256 ** a), F(1, 4 ** a)))
    for b in range(1, A + 4):
        j = A + 4 - b
        pts.append((('Y', b), 2 * F(1, 16 ** j), -4 * F(1, 16 ** (2 * j)) / 1000, F(1, 256 ** j), -F(1, 4 ** j)))
    L = 1000 / q ** A
    e = q ** A / 100
    pts.append((('Z', 1), e, -L, F(0), F(1)))
    pts.append((('Z', 2), F(0), -L - 1, F(0), F(0)))
    pts.append((('Z', 3), -e, -L, 32 * q ** A, F(-1)))
    mem = []
    for a in range(1, A + 1):
        mem.append(((('X', a), ('Y', A + 4 - a), ('Z', 1)), -12 * q ** a))
    mem.append(((('X', A), ('Y', 3), ('Z', 2)), 8 * q ** A))
    for a in range(A - 1, 0, -1):
        mem.append(((('X', a), ('Y', A + 2 - a), ('Z', 3)), q ** a))
    return pts, mem

def orient(p, r, t):
    return (r[0] - p[0]) * (t[1] - p[1]) - (r[1] - p[1]) * (t[0] - p[0])

def convex_in_order(xy):
    """strictly convex polygon with the corners in exactly this cyclic order:
    for every side (i, i+1) every other corner is strictly on the same side."""
    m = len(xy)
    signs = set()
    for i in range(m):
        p, r = xy[i], xy[(i + 1) % m]
        for k in range(m):
            if k == i or k == (i + 1) % m:
                continue
            o = orient(p, r, xy[k])
            if o == 0:
                return False, 0
            signs.add(o > 0)
    return len(signs) == 1, (1 if True in signs else -1)

def margins(P3, others):
    """P3: three lifted points (x, y, h). returns list of (h_k - plane(k)) for the others."""
    (x1, y1, h1), (x2, y2, h2), (x3, y3, h3) = P3
    ux, uy, uz = x2 - x1, y2 - y1, h2 - h1
    vx, vy, vz = x3 - x1, y3 - y1, h3 - h1
    nx, ny, nz = uy * vz - uz * vy, uz * vx - ux * vz, ux * vy - uy * vx
    assert nz != 0
    return [(nz * (h - h1) + nx * (x - x1) + ny * (y - y1)) / nz for (x, y, h) in others]

def is_lower_face(idx3, lifted):
    P3 = [lifted[i] for i in idx3]
    oth = [lifted[k] for k in range(len(lifted)) if k not in idx3]
    mg = margins(P3, oth)
    return all(v > 0 for v in mg), (min(mg) if mg else None)

def check_rule(A, verbose=True):
    pts, mem = build(A)
    names = [p[0] for p in pts]
    pos = {n: i for i, n in enumerate(names)}
    m = len(pts)
    assert m == 2 * A + 6 and len(mem) == 2 * A
    xy = [(p[1], p[2]) for p in pts]
    conv, sgn = convex_in_order(xy)
    times = [t for _, t in mem]
    incr = all(times[i] < times[i + 1] for i in range(len(times) - 1))
    allface = True
    worst = None
    for tri, th in mem:
        idx = tuple(pos[n] for n in tri)
        lifted = [(p[1], p[2], p[3] + th * p[4]) for p in pts]
        ok, mn = is_lower_face(idx, lifted)
        allface &= ok
        if not ok and worst is None:
            worst = (tri, th)
    pair_ok = all(len(set(t1) & set(t2)) <= 1 for (t1, _), (t2, _) in combinations(mem, 2))
    used = set(n for tri, _ in mem for n in tri)
    unused = [n for n in names if n not in used]
    if verbose:
        print(f"A={A:3d} m={m:3d} members={len(mem):3d} convex_in_stated_order={conv} "
              f"(turn {'counterclockwise' if sgn > 0 else 'clockwise'}) times_increasing={incr} "
              f"all_lower_faces={allface} pairs_share_at_most_one={pair_ok} unused_corners={unused}")
        if worst:
            print("   first failing member:", worst)
    return conv and incr and allface and pair_ok

def part_B(A):
    """heights s' = s - d (theta = -1) and t' = s + d (theta = +1); theta' = (theta+1)/2 in (0,1)."""
    pts, mem = build(A)
    pos = {p[0]: i for i, p in enumerate(pts)}
    ok = True
    for tri, th in mem:
        thp = (th + 1) / 2
        ok &= (0 < thp < 1)
        lifted = [(p[1], p[2], (1 - thp) * (p[3] - p[4]) + thp * (p[3] + p[4])) for p in pts]
        ok &= is_lower_face(tuple(pos[n] for n in tri), lifted)[0]
    return ok

# ---------- part C: certificates for the proof for all A ----------
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pmul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def pscale(a, c): return [c * x for x in a]
def peval(a, w): return sum(c * w ** i for i, c in enumerate(a))
def pshift(a, W):
    """coefficients of a(W + t) in t"""
    r = [F(0)]
    for c in reversed(a):
        r = padd(pmul(r, [F(W), F(1)]), [c])
    return r
def prev(a, deg):
    a = a + [F(0)] * (deg + 1 - len(a)); return list(reversed(a[:deg + 1]))

EPS0 = F(1, 1000)

def certificates():
    allok = True
    for name, delta, tau in (("row 1 (Z_1), theta=-12 q^a", 0, F(-12)), ("turn (Z_2), theta=8 q^A", 1, F(8)), ("row 3 (Z_3), theta=q^a", 2, F(1))):
        xi_j = 2 * F(1, 16 ** delta)
        eta_i = 1 + tau
        eta_j = F(1, 256 ** delta) - tau * F(1, 4 ** delta)
        sigma = (eta_j - eta_i) / (xi_j + 1)
        kappa = -(eta_i + sigma)          # = -l(0) in scaled units
        mL = [kappa, tau, sigma, F(0), F(1)]            # w^4 + sigma w^2 + tau w + kappa
        mR = [kappa, -tau, -2 * sigma, F(0), F(1)]      # w^4 - 2 sigma w^2 - tau w + kappa
        PL = pmul([F(-1), F(0), F(1)], [xi_j, F(0), F(1)])          # (w^2-1)(w^2+xi_j)
        PR = pmul([F(1), F(0), F(2)], [-xi_j, F(0), F(2)])          # (2w^2+1)(2w^2-xi_j)
        print(f"  {name}: sigma={sigma} kappa=-l(0)={kappa} (~{float(kappa):.6f}); mL(1)={peval(mL, F(1))}, mR(4^-{delta})={peval(mR, F(1, 4**delta))}")
        for side, mpoly, P, c0 in (("left", mL, PL, 0), ("right", mR, PR, delta)):
            K = 4
            fin_ok = True; minratio = None
            for c in range(-K, K + 1):
                if c == c0:
                    continue
                w = F(1, 4 ** c) if c >= 0 else F(4 ** (-c))
                v = peval(mpoly, w) - EPS0 * abs(peval(P, w))
                fin_ok &= (v > 0)
                r = peval(mpoly, w) / abs(peval(P, w))
                minratio = r if minratio is None else min(minratio, r)
            # tail w >= 4^K : T = m - eps*P, P > 0 there
            T = padd(mpoly, pscale(P, -EPS0))
            sh = pshift(T, 4 ** K)
            big_ok = all(c >= 0 for c in sh) and sh[0] > 0
            # tail 0 < w <= 4^-K : P < 0 there, T = m + eps*P ; u = 1/w >= 4^K
            T2 = padd(mpoly, pscale(P, EPS0))
            sh2 = pshift(prev(T2, 4), 4 ** K)
            small_ok = all(c >= 0 for c in sh2) and sh2[0] > 0
            # sign of P on the tails as assumed
            sgn_ok = peval(P, F(4 ** K)) > 0 and all(c >= 0 for c in pshift(P, 4 ** K)) \
                     and all(c <= 0 for c in pshift(prev(P, 4), 4 ** K))
            ok = fin_ok and big_ok and small_ok and sgn_ok
            allok &= ok
            print(f"     {side:5s}: finite |c|<={K} ok={fin_ok} (min of m/|P| = {float(minratio):.5f}); tail w>=4^{K} ok={big_ok}; tail w<=4^-{K} ok={small_ok}; sign of P on tails ok={sgn_ok}")
    return allok

# ---------- part D: time windows of section 2 (line picture, doubly long sequence) ----------
def windows():
    """bridge (left c=0, right c=delta); window of tau with all other line points strictly above.
    scaled points: left xi=-16^-c, eta=256^-c + tau 4^-c ; right xi=2*16^-c, eta=256^-c - tau 4^-c"""
    out = {}
    for delta in (0, 1, 2):
        lo, hi = None, None
        xi_i, xi_j = F(-1), 2 * F(1, 16 ** delta)
        for c in range(-8, 9):
            for side in ("L", "R"):
                if (side == "L" and c == 0) or (side == "R" and c == delta):
                    continue
                w = F(1, 4 ** c) if c >= 0 else F(4 ** (-c))
                xi = -w * w if side == "L" else 2 * w * w
                # eta = e0 + tau*e1 for each point
                e0k, e1k = w ** 4, (w if side == "L" else -w)
                e0i, e1i = F(1), F(1)
                e0j, e1j = F(1, 256 ** delta), -F(1, 4 ** delta)
                lam = (xi - xi_i) / (xi_j - xi_i)
                c0 = e0k - ((1 - lam) * e0i + lam * e0j)
                c1 = e1k - ((1 - lam) * e1i + lam * e1j)
                # need c0 + tau*c1 > 0
                if c1 > 0:
                    b = -c0 / c1; lo = b if lo is None else max(lo, b)
                elif c1 < 0:
                    b = -c0 / c1; hi = b if hi is None else min(hi, b)
                else:
                    assert c0 > 0
        out[delta] = (lo, hi)
    return out

# ---------- part E: identity of the proof ----------
def identity_test(A):
    pts, mem = build(A)
    pos = {p[0]: i for i, p in enumerate(pts)}
    ok = True; maxbeta = F(0)
    for tri, th in mem:
        i, j, z = (pts[pos[n]] for n in tri)
        H = lambda p: p[3] + th * p[4]
        xi_, xj_ = i[1], j[1]
        ell = lambda x: H(i) + (H(j) - H(i)) * (x - xi_) / (xj_ - xi_)
        ych = lambda x: -((xi_ + xj_) * x - xi_ * xj_) / 1000
        beta = (H(z) - ell(z[1])) / (z[2] - ych(z[1]))
        maxbeta = max(maxbeta, abs(beta))
        lifted = [(p[1], p[2], H(p)) for p in pts]
        idx = tuple(pos[n] for n in tri)
        for k, p in enumerate(pts):
            if k in idx:
                continue
            true_margin = margins([lifted[t] for t in idx], [lifted[k]])[0]
            if p[0][0] in "XY":
                formula = H(p) - ell(p[1]) + beta * (p[1] - xi_) * (p[1] - xj_) / 1000
            else:
                formula = (H(p) - ell(p[1])) - beta * (p[2] - ych(p[1]))
            ok &= (true_margin == formula)
    return ok, maxbeta

# ---------- part F: controls ----------
def controls(A):
    pts, mem = build(A)
    pos = {p[0]: i for i, p in enumerate(pts)}
    res = {}
    def count_ok(mem2, pts2=pts):
        n = 0
        for tri, th in mem2:
            lifted = [(p[1], p[2], p[3] + th * p[4]) for p in pts2]
            n += is_lower_face(tuple(pos[x] for x in tri), lifted)[0]
        return n
    res["as stated"] = count_ok(mem)
    res["times of rows 1 and 3 exchanged"] = count_ok([(tri, -th) for tri, th in mem])
    res["row-1 partner shifted by one (X_a, Y_(A+3-a), Z_1)"] = count_ok(
        [((tri[0], ('Y', tri[1][1] - 1), tri[2]), th) if tri[2] == ('Z', 1) else (tri, th) for tri, th in mem])
    pts_flat = [p if p[0][0] != 'Z' else (p[0], p[1], p[2], F(0), F(0)) for p in pts]
    res["far corners with heights 0"] = count_ok(mem, pts_flat)
    # cyclic order control: swap two corners in the list -> convexity test must fail
    xy = [(p[1], p[2]) for p in pts]; xy[0], xy[1] = xy[1], xy[0]
    res["convex test after swapping X_1, X_2 in the order (must be False)"] = convex_in_order(xy)[0]
    return res

# ---------- part G: one-interval statement on a line ----------
def line_vertex_test(trials=300, n=7, seed=386):
    rnd = random.Random(seed)
    bad = 0
    for _ in range(trials):
        xs = sorted(rnd.sample(range(-30, 31), n))
        s = [F(rnd.randint(-20, 20)) for _ in range(n)]
        d = [F(rnd.randint(-20, 20)) for _ in range(n)]
        crit = set()
        for i, j, k in combinations(range(n), 3):
            # collinear when (s_j + th d_j - s_i - th d_i)(x_k-x_i) = (s_k + th d_k - s_i - th d_i)(x_j-x_i)
            c0 = (s[j] - s[i]) * (xs[k] - xs[i]) - (s[k] - s[i]) * (xs[j] - xs[i])
            c1 = (d[j] - d[i]) * (xs[k] - xs[i]) - (d[k] - d[i]) * (xs[j] - xs[i])
            if c1 != 0:
                crit.add(-c0 / c1)
        crit = sorted(crit)
        tests = [crit[0] - 1] if crit else [F(0)]
        for a, b in zip(crit, crit[1:]):
            tests += [a, (a + b) / 2]
        if crit:
            tests += [crit[-1], crit[-1] + 1]
        for k in range(n):
            pat = []
            for th in tests:
                h = [s[t] + th * d[t] for t in range(n)]
                vert = True
                for i in range(k):
                    for j in range(k + 1, n):
                        lam = F(xs[k] - xs[i], xs[j] - xs[i])
                        if h[k] >= (1 - lam) * h[i] + lam * h[j]:
                            vert = False
                pat.append(vert)
            # contiguous?
            on = [t for t, v in enumerate(pat) if v]
            if on and on[-1] - on[0] + 1 != len(on):
                bad += 1
    return bad

# ---------- part H: true configuration, joined to far corner ----------
def far_join(A):
    pts, mem = build(A)
    m = len(pts)
    names = [p[0] for p in pts]
    thetas = set([F(0)] + [t for _, t in mem])
    for k in range(0, A + 3):
        for r in (1, 2, 3, 5, 8, 12, 20, 40):
            thetas.add(F(r) * q ** k); thetas.add(-F(r) * q ** k)
    thetas = sorted(thetas)
    joined = {a: [] for a in range(1, A + 1)}
    for th in thetas:
        lifted = [(p[1], p[2], p[3] + th * p[4]) for p in pts]
        faces = [t for t in combinations(range(m), 3) if is_lower_face(t, lifted)[0]]
        for a in range(1, A + 1):
            i = a - 1
            joined[a].append(any(i in t and any(names[v][0] == 'Z' for v in t) for t in faces))
    res = {}
    for a in range(1, A + 1):
        on = [t for t, v in enumerate(joined[a]) if v]
        contiguous = (not on) or (on[-1] - on[0] + 1 == len(on))
        res[a] = (contiguous, (float(thetas[on[0]]), float(thetas[on[-1]])) if on else None, len(on))
    return res, len(thetas)

if __name__ == "__main__":
    t0 = time.time()
    print("PART A: direct exact check of the rule")
    As = [2, 3, 4, 5, 6, 8, 12, 16, 24, 32]
    if len(sys.argv) > 1:
        As = [int(v) for v in sys.argv[1:]]
    resA = {A: check_rule(A) for A in As}
    print("  all pass:", all(resA.values()), f"({time.time()-t0:.1f}s)")
    print("PART B: same members with s'=s-d, t'=s+d, theta'=(theta+1)/2 in (0,1)")
    print("  ", {A: part_B(A) for A in (2, 3, 4, 8, 16)})
    print("PART C: certificates for the proof for all A (eps0 = 1/1000)")
    print("  all certificates ok:", certificates())
    print("PART D: line-picture windows of tau = theta*64^a")
    for delta, (lo, hi) in windows().items():
        print(f"  bridge (X_a, Y_j=a+{delta}): tau in ({lo} ~ {float(lo):.5f}, {hi} ~ {float(hi):.5f})")
    print("PART E: identity margin = [H_k - l(x_k)] + beta (x_k-x_i)(x_k-x_j)/1000 (arc), far corners likewise")
    for A in (2, 3, 5, 8, 16):
        ok, mb = identity_test(A)
        print(f"  A={A}: identity exact={ok}, max |beta| = {float(mb):.3e}")
    print("PART F: controls, A=6 (number of members that are lower faces, out of 12)")
    for k, v in controls(6).items():
        print("  ", k, "->", v)
    print("PART G: one-interval statement on a line, random exact test: violations =", line_vertex_test())
    print("PART H: true configuration, sampled times: is 'X_a in a lower face with a far corner' contiguous in time?")
    for A in (3, 4):
        res, nth = far_join(A)
        print(f"  A={A} ({nth} sampled times):", res)
    print(f"total {time.time()-t0:.1f}s")
