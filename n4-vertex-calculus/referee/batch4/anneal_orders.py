"""Item 3b: maximise Sigma_l |S_l^sigma| over planar paths g (n+1 points of S^2) for fixed orders sigma, and jointly over
(g, sigma).  Any value found is realised in 4D by steep heights (checked), so a value > k^2 would refute R1*.
Also: the values on Theorem C's planar data."""
import sys, time, itertools, numpy as np
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *
from model2d import *

def value(tab, order):
    S = S_by_order(tab, order); return sum(abs(x) for x in S.values())

def anneal_g(n, order, seconds, seed, joint=False, g0=None):
    rng = np.random.default_rng(seed); n1 = n + 1
    g = unit(rng.standard_normal((n1, 3))) if g0 is None else g0.copy()
    order = list(order)
    tab = pair_table(g); cur = value(tab, order); best = (cur, g.copy(), list(order)); t0 = time.time(); ne = 0
    while time.time() - t0 < seconds:
        frac = (time.time() - t0) / seconds; T = 1.0 * (1 - frac) + 0.05; sig = 0.5 * (1 - frac) + 0.02
        g2 = g.copy(); o2 = list(order)
        if joint and rng.random() < 0.3:
            a, b = rng.choice(n1, 2, replace=False); o2[a], o2[b] = o2[b], o2[a]
            tab2 = tab
        else:
            m = int(rng.integers(1, 3)); idx = rng.choice(n1, m, replace=False)
            g2[idx] += sig * rng.standard_normal((m, 3)); g2 = unit(g2)
            tab2 = pair_table(g2)
        ne += 1
        v2 = value(tab2, o2)
        if v2 >= cur or rng.random() < np.exp((v2 - cur) / T):
            g, order, tab, cur = g2, o2, tab2, v2
            if cur > best[0]: best = (cur, g.copy(), list(order))
    return best, ne

def realise_and_check(g, order, val):
    tab = pair_table(g); S = S_by_order(tab, order)
    signs = [1 if S.get(l, 0) >= 0 else -1 for l in order]
    h, rho = steep_heights(tab, order, signs)
    M = np.array([0, 0, 0, 1.0]); B = np.eye(4)[:3]
    C = build(g, h, B, M)
    x4 = vertex_raw(C, 0)['x']; d = deg_raw(C); w = link_degree_raw(C, 0)
    return x4, d, w, rho, C

if __name__ == '__main__':
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 60
    print('--- Theorem C planar data (v = 0): Sigma_l |S_l^sigma| for the four named orders; all orders at V = 7, 9 ---')
    for V in (7, 9, 11, 13):
        C = thmC(V); g, h, B, M = planar_data(C, 0); tab = pair_table(g); n = V - 2; n1 = n + 1; k = (V - 3) // 2
        vals = {nm: value(tab, o) for nm, o in [('path', list(range(n1))), ('reverse', list(range(n1))[::-1]),
                                                ('outside_in', outside_in(n1)), ('even_first', even_first(n1))]}
        extra = ''
        if V <= 9:
            allv = [value(tab, o) for o in itertools.permutations(range(n1))]
            extra = f'; all {len(allv)} orders: max {max(allv)}, min {min(allv)}'
        print(f'V={V} k^2={k*k} k^2-k+1={k*k-k+1}: U={sum(1 for t in tab.values() if t[0])}', vals, extra)
    print()
    for V in (7, 9, 11, 13):
        n = V - 2; n1 = n + 1; k = (V - 3) // 2
        for nm, order in [('path', list(range(n1))), ('outside_in', outside_in(n1)), ('even_first', even_first(n1))]:
            bests = []
            for seed in range(3):
                (val, g, o), ne = anneal_g(n, order, secs / 3, 100 * V + seed)
                bests.append((val, g))
            val, g = max(bests, key=lambda t: t[0])
            x4, d, w, rho, Cb = realise_and_check(g, order, val)
            print(f'V={V} k^2={k*k} k^2-k+1={k*k-k+1} order={nm:11s}: max Sigma|S_l| found = {val}  (4D realisation x_0={x4}, deg={d}, w={w}, rho={rho:.2e})', flush=True)
            np.save(f'/home/claude/ref/out/order_{nm}_V{V}.npy', Cb)
        # joint over (g, sigma)
        bests = []
        for seed in range(3):
            (val, g, o), ne = anneal_g(n, list(range(n1)), secs / 3, 900 + 10 * V + seed, joint=True)
            bests.append((val, g, o))
        val, g, o = max(bests, key=lambda t: t[0])
        x4, d, w, rho, Cb = realise_and_check(g, o, val)
        print(f'V={V} k^2={k*k}: JOINT max over (planar path, order) found = {val} at order {o}  (4D: x_0={x4}, deg={d}, w={w})', flush=True)
        np.save(f'/home/claude/ref/out/order_joint_V{V}.npy', Cb)
