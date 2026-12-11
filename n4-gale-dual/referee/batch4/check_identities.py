"""Item 1: I1, I2 (i)-(iv), L1, P326, the hemisphere statement, on random maps V=7..15 and on every package map.
All quantities from ref4lib (own code).  Orientation deg >= 0 for I1 (uses q); I2 is orientation-free and is also
checked in the raw orientation."""
import sys, time, numpy as np
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *
from maps4 import package_maps

def check_map(C, name, stats):
    V = len(C); k, D = kD(V)
    P = full_profile(C)                      # deg >= 0
    C = P['C']; d = P['deg']; q = P['q']
    s, Minv, _ = signs_and_inv(C)
    # X = n_1 at several generic u, must be constant; also n_0 = n_4 = deg (P326), n_3 = n_1
    rng = np.random.default_rng(99)
    nk = [nkappa_raw(C, unit(rng.standard_normal((1, 4)))[0], s, Minv) for _ in range(3)]
    for a in nk:
        assert a[0] == d and a[4] == d, ('ThmL/P326', name, a, d)
        assert a[1] == a[3], ('n1=n3', name, a)
        assert a[0] == nk[0][0] and a[1] == nk[0][1] and a[2] == nk[0][2], ('X not constant', name, nk)
    X = int(nk[0][1])
    W = np.array([r['w'] for r in P['rows']])
    assert W.sum() == 4 * d + X, ('n4-bounds', name, W.sum(), 4 * d + X)
    for r in P['rows']:
        v = r['v']; x = r['x']; w = r['w']
        # L1 and its two halves
        assert x + w == 2 * d, ('L1', name, v)
        assert r['fixminus'] == d, ('fixminus = deg', name, v, r['fixminus'], d)
        assert r['fixplus'] == d - w, ('fixplus = deg - w', name, v)
        kk = (V - 2) // 2                      # = k for odd V, ceil((V-3)/2) for even V
        assert abs(w) <= kk, ('L2', name, v, w)
        if V % 2 == 1:
            # I1
            Delta = k - W
            lhs = 2 * (k * k - x)
            rhs = Delta.sum() - Delta[v] + (r['M1'] - r['qv'])
            assert lhs == rhs, ('I1', name, v, lhs, rhs)
            assert r['M1'] - r['qv'] == X - k - Delta[v], ('I1b', name, v)
        # I2
        dp, dm, y, degp = r['dBp'], r['dBm'], r['y'], r['degp']
        assert x == 2 * degp - y, ('I2(i)', name, v, x, degp, y)
        assert d == degp - dm, ('I2(ii)', name, v)
        assert w == dp - dm, ('I2(iii)', name, v)
        assert abs(dp) <= (V - 3) // 2 and abs(dm) <= (V - 3) // 2, ('I2(iv)', name, v, dp, dm)   # ceil((V-4)/2) = floor((V-3)/2)
        stats['ymin'] = min(stats.get('ymin', 99), y)
        stats['M1q_min'] = min(stats.get('M1q_min', 99), r['M1'] - r['qv'])
        stats['vertices'] += 1
    stats['maps'] += 1
    return d, q, X, P

if __name__ == '__main__':
    t0 = time.time(); stats = dict(maps=0, vertices=0)
    # random maps
    rng = np.random.default_rng(20261211)
    nrand = 0
    for V in range(7, 16):
        for i in range(30 if V % 2 == 1 else 8):
            C = unit(rng.standard_normal((V, 4)))
            try:
                check_map(C, f'rand V{V} #{i}', stats); nrand += 1
            except (ValueError, AssertionError) as e:
                if isinstance(e, AssertionError): raise
                print('skipped (non-generic)', V, i, e)
    print(f'random maps checked: {nrand}  (vertices {stats["vertices"]})  {time.time()-t0:.1f}s')
    # package maps
    st2 = dict(maps=0, vertices=0)
    worst = []
    for name, C in package_maps():
        d, q, X, P = check_map(C, name, st2)
        V = len(C); k, D = kD(V)
        M1q = [r['M1'] - r['qv'] for r in P['rows']]
        worst.append((min(M1q), V, q, name))
        print(f'{name[:50]:50s} V={V:2d} deg={d:2d} D={D:2d} q={q:2d} X={X:3d} max x={max(r["x"] for r in P["rows"]):3d} k2={k*k:2d} '
              f'min w={min(r["w"] for r in P["rows"]):2d} min y={min(r["y"] for r in P["rows"]):3d} min(M1-qv)={min(M1q):3d}')
    print(f'package maps checked: {st2["maps"]} maps, {st2["vertices"]} vertices; all of L1, L2, P326, n4, I1, I2(i)-(iv) hold.')
    print('most negative M1 - q_v over package maps:', sorted(worst)[:5])
    print(f'total {time.time()-t0:.1f}s')
