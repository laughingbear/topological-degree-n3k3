"""Even V: the value D(V) = (V-2)(V-4)/8 is attained on C(V,4) itself (correction to the fifth addendum, section 6).

Take the cyclic map on C(V-1,4), V-1 odd, of degree D(V-1) = (V-2)(V-4)/8, and insert one new vertex between k and k+1
at C_k + C_{k+1} + (small perturbation).  The polygon on S^3 changes only by subdividing one short edge and moving the
new vertex slightly, so lk(Gamma, -Gamma), and with it the degree, is unchanged.  This script builds integer maps for
V = 8, 10, 12, 14, 16, checks that all 4x4 minors are nonzero, and evaluates the degree exactly at three generic u.
Output: ../data/inserted_maps.json
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import json, math, random
from exact import Map

def cyclic_int(V, scale=10 ** 6):
    out = []
    for i in range(V):
        t = math.pi * i / V
        out.append(tuple(round(scale * (-1) ** i * c) for c in (math.cos(t), math.sin(t), math.cos(3 * t), math.sin(3 * t))))
    return out

rng = random.Random(2026)
res = {}
for V in (8, 10, 12, 14, 16):
    base = cyclic_int(V - 1)
    Mb = Map(base)
    db = {Mb.deg(rng) for _ in range(3)}
    k = 3
    while True:
        new = tuple(a + b + rng.randint(-2000, 2000) for a, b in zip(base[k], base[k + 1]))
        C = base[:k + 1] + [new] + base[k + 1:]
        try:
            M = Map(C)
        except ValueError:
            continue
        if M.all_minors_nonzero():
            break
    d = {M.deg(rng) for _ in range(3)}
    D = (V - 2) * (V - 4) // 8
    assert len(d) == 1 and len(db) == 1
    print(f"V = {V}: cyclic map on C({V-1},4) has degree {db.pop()}; after insertion, degree on C({V},4) = {d.copy().pop()}"
          f" (D(V) = {D}); all 4x4 minors nonzero")
    assert abs(d.pop()) == D
    res[f"inserted_V{V}_deg{D}"] = [list(c) for c in C]
json.dump(res, open(os.path.join(HERE, "..", "data", "inserted_maps.json"), "w"), indent=0)
print("written ../data/inserted_maps.json")
