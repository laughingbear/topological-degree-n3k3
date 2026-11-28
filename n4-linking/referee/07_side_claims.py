"""Two side claims of REVIEW.md: (i) number of cyclic orders of C(6,4) and C(7,4); (ii) the published
systems are polygons on torus curves of type ((V-1)/2,(V-3)/2) (angles of (C1,C2) and (C3,C4) advance by
fixed multiples of 2 pi / V).  Usage: python3 07_side_claims.py <cyclic_systems.json>"""
import json, math, sys
from lib import cyclic_orders, gale_facets
print("cyclic orders with p0 = 0:  V=6:", len(cyclic_orders(gale_facets(6), 6)), "(= 2 * 6 classes)   V=7:", len(cyclic_orders(gale_facets(7), 7)))
d = json.load(open(sys.argv[1]))
for k in ("7", "9", "11", "13"):
    C = d[k]["C"]; V = int(k)
    a = [round(math.atan2(C[1][v], C[0][v]) / (2 * math.pi / V)) % V for v in range(V)]
    b = [round(math.atan2(C[3][v], C[2][v]) / (2 * math.pi / V)) % V for v in range(V)]
    pa, pb = (a[1] - a[0]) % V, (b[1] - b[0]) % V
    ok = all((a[v] - a[0]) % V == (pa * v) % V and (b[v] - b[0]) % V == (pb * v) % V for v in range(V))
    print(f"N = {k}: angle steps {pa - V if pa > V / 2 else pa}, {pb - V if pb > V / 2 else pb} (units of 2 pi/V), "
          f"consistent for all vertices: {ok};  (V-1)/2, (V-3)/2 = {(V - 1) // 2}, {(V - 3) // 2};  product = {(V-1)*(V-3)//4}")
