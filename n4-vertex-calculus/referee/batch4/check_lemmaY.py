"""Item 2 (I3): recompute y_v, deg(Gamma'), deg, x_v on the three P350-redo maps at v = 0 (float with margins, plus an
exact rational re-check of every sign that enters y_0 and deg), then run an own minimiser of y_0 at V = 9, 11, 13."""
import sys, time, numpy as np
from fractions import Fraction
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *
from ref4lib import _det4
from maps4 import package_maps

def exact_fan(C, v):
    """exact rational (deg_B(C_v), deg_B(-C_v)) over the fan (v-1, v+1, j, j+1)."""
    V = len(C); Cf = [[Fraction(float(x)) for x in row] for row in C]; M = Cf[v]
    a, b = (v - 1) % V, (v + 1) % V; dp = dm = 0
    for step in range(2, V - 2):
        j = (v + step) % V; j1 = (j + 1) % V
        B = [Cf[a], Cf[b], Cf[j], Cf[j1]]; D = _det4(B); assert D != 0
        lam = []
        for m in range(4):
            Bm = [r[:] for r in B]; Bm[m] = M; lam.append(_det4(Bm) / D)
        assert all(l != 0 for l in lam)
        st = 1 if D > 0 else -1
        if all(l > 0 for l in lam): dp += st
        elif all(l < 0 for l in lam): dm += st
    return dp, dm

def anneal_y(V, seconds, seed, v=0, require_deg_pos=False):
    """minimise y_v = deg_B(C_v) + deg_B(-C_v) in the deg >= 0 orientation (reflect when deg < 0).
    If require_deg_pos: only states with deg >= 1 are accepted (so the orientation is unambiguous)."""
    rng = np.random.default_rng(seed); k = (V - 3) // 2
    def prof(C):
        try:
            d = deg_raw(C)
            if d < 0: C = reflect(C); d = -d
            if require_deg_pos and d == 0: return None
            dp, dm = fan_raw(C, v)
            return C, d, dp + dm, dp, dm
        except (ValueError, AssertionError, np.linalg.LinAlgError):
            return None
    p = None
    while p is None: p = prof(unit(rng.standard_normal((V, 4))))
    C, d, y = p[0], p[1], p[2]; best = p; t0 = time.time(); ne = 0; hist = {}
    while time.time() - t0 < seconds:
        frac = (time.time() - t0) / seconds; T = 1.0 * (1 - frac) + 0.03; sig = 0.4 * (1 - frac) + 0.02
        C2 = C.copy(); n = int(rng.integers(1, 3)); vs = rng.choice(V, n, replace=False)
        C2[vs] += sig * rng.standard_normal((n, 4)); C2 = unit(C2); ne += 1
        p2 = prof(C2)
        if p2 is None: continue
        hist[p2[2]] = hist.get(p2[2], 0) + 1
        if p2[2] <= y or rng.random() < np.exp((y - p2[2]) / T):
            C, d, y = p2[0], p2[1], p2[2]
            if y < best[2]: best = p2
        if rng.random() < 0.002:        # occasional restart from the best
            C, d, y = best[0], best[1], best[2]
    return best, ne, hist

if __name__ == '__main__':
    print('--- P350-redo maps (claimed: V=9,11,13 at v=0: y = -5,-5,-8; deg(Gamma\') = -2,-2,-4; deg in {0,1}) ---')
    for name, C in package_maps():
        if not name.startswith('p350redo'): continue
        V = len(C); k = (V - 3) // 2
        C, d = orient(C)
        s, Minv, _ = signs_and_inv(C)
        vr = vertex_raw(C, 0, s, Minv); w = link_degree_raw(C, 0, s)
        dp, dm = fan_raw(C, 0); degp = deg_raw(delete_vertex(C, 0))
        edp, edm = exact_fan(C, 0)
        ex, eP, eQ, mg = exact_vertex(C, 0)
        ed = exact_deg(C, unit(np.random.default_rng(5).standard_normal((1, 4)))[0])
        print(f'{name}: V={V} k={k}  deg={d} (exact {ed})  q={int((s<0).sum())}  x_0={vr["x"]} (exact {ex}, min |lam| {mg:.2e})  w_0={w}  '
              f'deg_B(+C_0)={dp} deg_B(-C_0)={dm} (exact {edp},{edm})  y_0={dp+dm}  deg(Gamma minus 0)={degp}  '
              f'checks: y=2deg\'-x {dp+dm == 2*degp - vr["x"]}, deg=deg\'-dBm {d == degp - dm}, w=dBp-dBm {w == dp-dm}; -k={-k}, -(2k-1)={-(2*k-1)}')
        if d == 0:
            Cr = reflect(C); dpr, dmr = fan_raw(Cr, 0)
            print(f'   NOTE deg = 0: the reflected map also has deg = 0 and y_0 = {dpr+dmr}; the sign of y_0 is a convention here.')
    print()
    print('--- own minimiser of y_0 (deg >= 0 orientation), then with deg >= 1 enforced ---')
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 75
    for V in (9, 11, 13):
        k = (V - 3) // 2
        for rq in (False, True):
            (Cb, d, y, dp, dm), ne, hist = anneal_y(V, secs, 4000 + V + 100 * rq, require_deg_pos=rq)
            degp = deg_raw(delete_vertex(Cb, 0)); x0 = vertex_raw(Cb, 0)['x']
            print(f'V={V} k={k} deg>=1 enforced={rq}: min y_0 = {y}  (-k={-k}, bound -(2k-1)={-(2*k-1)})  at deg={d}, deg(Gamma\')={degp}, '
                  f'x_0={x0}, (dBp,dBm)=({dp},{dm}); evals {ne}; y-histogram {dict(sorted(hist.items()))}', flush=True)
            np.save(f'/home/claude/ref/out/ownY_V{V}_degpos{int(rq)}.npy', Cb)
