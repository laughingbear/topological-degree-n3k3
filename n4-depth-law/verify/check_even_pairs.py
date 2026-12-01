"""Even V: maps with S({x,y}) = w_x + w_y - w_xy = 2b (so the unconditional pair bound 2b - 1 fails).

By Theorem 1-4 of h2-proof.md such a pair is never a half-space set, occurs only at even V and even cyclic distance,
and always has (w_x, w_y, w_xy) = (b, b, 0).  This script checks the maps in ../data/even_pair_maps.json exactly:
all 4x4 minors nonzero, w_x, w_y, w_xy, S, and deg C - deg C^({x,y}) = S (twist-cost formula).
Output: ../logs/check_even_pairs.txt
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import json, random, collections
from exact import Map

rng = random.Random(7)
maps = json.load(open(os.path.join(HERE, "..", "data", "even_pair_maps.json")))
summary = collections.Counter()
for name, rec in maps.items():
    M = Map(rec["C"]); x, y = rec["pair"]; V = M.V; b = (V - 3) // 2
    assert M.all_minors_nonzero()
    wx, wy, wxy = M.w({x}, rng), M.w({y}, rng), M.w({x, y}, rng)
    d, d2 = M.deg(rng), M.negate({x, y}).deg(rng)
    S = wx + wy - wxy
    dist = min((x - y) % V, (y - x) % V)
    assert S == d - d2, name
    assert abs(S) == 2 * b and (wx, wy, wxy) in ((b, b, 0), (-b, -b, 0)), name
    assert V % 2 == 0 and dist % 2 == 0, name
    summary[(V, dist)] += 1
    if rec.get("show"):
        print(f"{name}: V = {V}, pair {x, y} (cyclic distance {dist}), (w_x, w_y, w_xy) = {wx, wy, wxy}, |S| = {abs(S)} = 2b; "
              f"deg C = {d}, deg C^(x,y) = {d2}")
print("all maps checked exactly; counts by (V, cyclic distance):", dict(sorted(summary.items())))
