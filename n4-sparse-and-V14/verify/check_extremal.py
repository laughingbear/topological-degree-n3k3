"""Exact check of the configurations at the bound (data/extremal.json, found by the referee of the 11-30 review).

Each entry gives either points P_k in Z^3 (key 'P'; lifted to L_k = (P_k, 1)) or the lifted vectors L_k in Z^4 directly
(key 'L'; last coordinate positive), and a set U.  The map is C = L with the vectors of U negated, so U is a half-space
set (functional = minus the last coordinate).  Checked: all 4x4 minors nonzero, the degree at two generic u, and
|deg| = f_b(h) = hb - h(h-1)/2 with h = |U| <= b + 1, i.e. the depth law (H) is attained.
Usage: python3 -I check_extremal.py
"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact import Map, lift_points

here = os.path.dirname(os.path.abspath(__file__))
data = json.load(open(os.path.join(here, '..', 'data', 'extremal.json')))
rng = random.Random(7); bad = 0
for e in data:
    V, U = e['V'], set(e['U']); b = (V - 3) // 2; h = len(U); f = h * b - h * (h - 1) // 2
    if 'P' in e:
        M = Map(lift_points(e['P'], U))
    else:
        assert all(v[3] > 0 for v in e['L'])
        M = Map([tuple(-x for x in v) if k in U else tuple(v) for k, v in enumerate(e['L'])])
    ok_minors = M.all_minors_nonzero(); d1, d2 = M.deg(rng), M.deg(rng)
    good = ok_minors and d1 == d2 and abs(d1) == f == e['f'] == e['absdeg'] and h <= b + 1
    bad += not good
    print(f"V={V:2d} b={b} h={h} U={sorted(U)}: minors nonzero {ok_minors}; deg {d1} (second u: {d2}); f_b(h) = {f}; "
          f"{'at the bound' if good else 'MISMATCH'}")
print(f'{len(data)} configurations, {len(data) - bad} exactly at the bound of (H)')
sys.exit(1 if bad else 0)
