"""climbD421.py -- P421 PH7: climbs on real integer paths scored by the (D-end) margin
   min over the two ends of [Phi_LP(gamma) - Phi_LP(gamma minus the two end vertices)] - (n - 2),  among paths with U > B(n).
Float LPs for the score; candidates with margin > 1e-6 are returned and re-decided exactly by the caller (dend421.dend)."""
import random, time
import lib18, lib421, climb421

def lpf(st):
    if st.P == 0 or st.U == 0: return 0.0
    return lib18.lp_max(st.xvec(), st.rows(), st.P)[0]

def evalD(g):
    st = climb421.struct_of(g)
    if st is None: return None
    n = st.n; Bn = lib421.B(n)
    if st.U <= Bn: return (0, float(st.U - Bn - 50), st.U), dict(U=st.U)
    lp = lpf(st); m0 = lpf(lib421.minor(st, (0, 1))); mn = lpf(lib421.minor(st, (n - 1, n)))
    marg = min(lp - m0, lp - mn) - (n - 2)
    return (1, round(marg, 6), st.U), dict(U=st.U, lp=lp, m0=m0, mn=mn)

def climb(args):
    seed, N, seconds, starts = args
    rnd = random.Random(seed); t0 = time.time(); nev = 0; best = None; viol = []; restarts = 0; zero = 0
    while time.time() - t0 < seconds:
        if starts and rnd.random() < 0.7: g = list(rnd.choice(starts))
        else: g = [tuple(rnd.randint(-1000, 1000) for _ in range(3)) for _ in range(N)]
        r = evalD(g)
        if r is None: continue
        sc, info = r; stale = 0; restarts += 1
        while stale < 120 and time.time() - t0 < seconds:
            v = rnd.randrange(len(g)); c = rnd.randrange(3); step = rnd.choice((1, 2, 5, 20, 80, 300)) * rnd.choice((-1, 1))
            h = list(g); w = list(h[v]); w[c] += step; h[v] = tuple(w)
            r2 = evalD(h); nev += 1
            if r2 is None: continue
            if r2[0] >= sc:
                stale = 0 if r2[0] > sc else stale + 1; g, sc, info = h, r2[0], r2[1]
                if sc[0] == 1 and abs(sc[1]) <= 1e-6: zero += 1
                if sc[0] == 1 and sc[1] > 1e-6: viol.append(dict(g=g, score=sc, info=info)); break
            else: stale += 1
            if best is None or sc > best[0]: best = (sc, info, g)
    return dict(seed=seed, N=N, evals=nev, restarts=restarts, best=best, zero_steps=zero, viol=viol)
