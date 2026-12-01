# Certificate: the depth law (H) exactly as stated in CLAIMS.md section 0 (no range for h) fails at even V for h = V/2.
# Degree computed three ways: referee's code with two test vectors, and the bundle's own real.py (degs) as a cross-check.
import sys, random, itertools
from topdeg import *
sys.path.insert(0, sys.argv[1]); import real as B     # bundle code, used ONLY as an independent cross-check here
maps = {
 8: [[12, -10, -27, -20], [-109, 213, -101, 151], [7310, -19636, -6566, 7796], [35, -240, 226, -156], [-18372, 86964, 8286, -20919], [-609, -166, -647, -249], [-10, 22, 13, -13], [132, -325, 211, 313]],
 10: [[6033, 4168, -6003, -7011], [-2969, -2530, 1772, 2212], [325, 305, 95, 180], [-83, 149, 60, -14], [1, -26, -31, -43], [-4, 159, 420, 1172], [-16, -7, -51, -262], [1393, 201, 1175, 347], [-219, 17, 291, 6035], [-479, 48, 1019, -2806]],
 7: [[1119, 114, 662, 478], [-4416, 349, -15522, -6293], [232, -514, 926, 400], [-47393, 48189, 594, -26468], [387, -409, -577, 184], [5979, -1016, 1350, 949], [-3846, -10, 3, -772]],
}
rng = random.Random(5)
for V, C in maps.items():
    b = (V - 3) // 2
    assert all(det4(*[C[i] for i in S]) != 0 for S in itertools.combinations(range(V), 4)), 'not a map'
    ds = set()
    for _ in range(5):
        u = rand_u(rng); ds.add(Map(C, u).deg()); ds.add(B.degs(C, u, B.facets(V))[0])
    assert len(ds) == 1; d = ds.pop()
    print(f'V={V} b={b}: all {len(list(itertools.combinations(range(V),4)))} minors nonzero; deg C = {d} (5 test vectors, two implementations)')
    seen = {}
    for _ in range(20000):
        l = [rng.randint(-9, 9) for _ in range(4)]; v = [sum(a * x for a, x in zip(l, c)) for c in C]
        if 0 in v: continue
        U = tuple(i for i in range(V) if v[i] > 0); h = len(U)
        if h not in seen: seen[h] = (l, U)
    for h in sorted(seen):
        l, U = seen[h]; f = h * b - h * (h - 1) // 2; M = Map(C, rand_u(rng))
        assert M.deg(bits(U)) == 0                      # (A2)
        print(f'   half-space set of size {h}: l = {l}, U = {U}; f_b(h) = {f}; (H) says |deg| <= {f}: {"VIOLATED" if abs(d) > f else "ok"}')
