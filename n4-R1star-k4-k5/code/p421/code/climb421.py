"""climb421.py -- P421 PH3/T4: small climbs on real integer paths.
mode 'P': score (U > B, U - 2 nu - B, U)           -> a (P_pack) violation is U - 2 nu - B > 0.
mode 'I': score (U > B, d2, U), d2 = min over the two ends of [ceil((a - (n-2))/2)^+ - (nu - nu(two-vertex end minor))]
                                                    -> an (I2) violation is d2 > 0 (reported separately for need > 0 and need = 0).
Moves: one coordinate of one vertex changed by a random integer step; degenerate configurations are skipped.
Every reported violation candidate is re-evaluated from scratch (exact integer chirotope, exact ILP, exact certificate assert in lib421)."""
import json, random, time, sys
from fractions import Fraction as Fr
import lib18, lib421, run421b

def struct_of(g):
    try: return lib18.Struct(len(g), lib18.chi_from_points(g))
    except ValueError: return None

def evalP(g):
    st = struct_of(g)
    if st is None: return None
    Bn = lib421.B(st.n)
    if st.U <= Bn: return (0, st.U - Bn, st.U), dict(U=st.U, nu=None)
    nu = lib421.nu_of(st); return (1, st.U - 2 * nu - Bn, st.U), dict(U=st.U, nu=nu)

def evalI(g):
    st = struct_of(g)
    if st is None: return None
    n = st.n; Bn = lib421.B(n)
    if st.U <= Bn: return (0, st.U - Bn - 50, st.U), dict(U=st.U)
    nu = lib421.nu_of(st); d = []
    for drop in ((0, 1), (n - 1, n)):
        a = sum(1 for p in st.crossing if set(st.sets[p]) & set(drop)); need = max(0, -(-(a - (n - 2)) // 2))
        d.append(need - (nu - lib421.nu_of(lib421.minor(st, drop))))
    return (1, min(d), st.U), dict(U=st.U, nu=nu, d=d)

def to_int(g, scale=2000):
    m = max(abs(float(x)) for v in g for x in v)
    return [tuple(int(round(float(x) / m * scale)) for x in v) for v in g]

def climb(args):
    seed, mode, N, seconds, starts = args
    rnd = random.Random(seed); ev = evalP if mode == 'P' else evalI; t0 = time.time(); nev = 0; best = None; viol = []; restarts = 0; tight = 0
    while time.time() - t0 < seconds:
        if starts and rnd.random() < 0.7: g = list(rnd.choice(starts))
        else: g = [tuple(rnd.randint(-1000, 1000) for _ in range(3)) for _ in range(N)]
        r = ev(g)
        if r is None: continue
        sc, info = r; stale = 0; restarts += 1
        while stale < 120 and time.time() - t0 < seconds:
            v = rnd.randrange(len(g)); c = rnd.randrange(3); step = rnd.choice((1, 2, 5, 20, 80, 300)) * rnd.choice((-1, 1))
            h = list(g); w = list(h[v]); w[c] += step; h[v] = tuple(w)
            r2 = ev(h); nev += 1
            if r2 is None: continue
            if r2[0] >= sc:
                stale = 0 if r2[0] > sc else stale + 1; g, sc, info = h, r2[0], r2[1]
                if sc[0] == 1 and sc[1] == 0: tight += 1
                if sc[0] == 1 and sc[1] > 0: viol.append(dict(g=g, score=sc, info=info)); break
            else: stale += 1
            if best is None or sc > best[0]: best = (sc, info, g)
    return dict(seed=seed, mode=mode, N=N, evals=nev, restarts=restarts, best=best, tight_steps=tight, viol=viol)
