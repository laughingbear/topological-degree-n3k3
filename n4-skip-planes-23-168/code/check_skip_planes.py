"""Addendum 45: exact checks of skip splitting, the plane-crossing bound for the half-polygons, and the constant 23/168.

Exact integer arithmetic throughout. Reuses the S^3 primitives of Addendum 43 and the perturbed quantities of Addendum 44.
Usage:  python3 -I check_skip_planes.py

For a closed geodesic V-gon G = (p_0, ..., p_{V-1}) (integer 4-vectors):
  x      = lk(G, -G)                         (= 2 deg on C(V,4))
  G2     = skip polygon sum_j [p_{j-1}, p_{j+1}]; for V even it is G_ev + G_od (vertices of even / odd index)
  x2     = lk(G, -G2)
  sigma  = x(G_ev) + x(G_od) (V even),  x(H) = lk(H, -H)
  m      = sum_j I(H_j, -Delta_j), H_j the half-polygon (V even) or G2 (V odd) that contains the edge [p_{j-1}, p_{j+1}]
  A_j, B_j = non-adjacent edges of G crossing / not crossing P_j = span(p_{j-1}, p_j, p_{j+1});  mu_j = min(A_j, B_j)
  beta_j = edges of H_j strictly crossing P_j (the edges touching P_j excluded)
  a      = 1/2 sum_j #(G1 cap P_j) for a small perturbation G1 (as in Addendum 44),  b = 1/2 sum_j B_j
Checks:  Lemma 45.2  x2 = sigma + m (V even),  x2 = x(G2)/2 + m/2 (V odd)  -- exact
         Lemma 45.3  beta_j <= mu_j (V even), beta_j <= 2 mu_j (V odd);  |m| <= 1/2 sum mu + V/2 (even), <= sum mu + V (odd)
         Cor. 45.5   |x(H)| <= 1/2 sum beta + (n/2) min beta + t n   (t = 3 for a half-polygon, 5 for G2, V odd)
         Thm 45.6    |x2| <= 3/2 sum mu + 7V/2 (even), + 3V (odd);  hence |x2| <= 3b + 7V/2
         Prop 45.1   |x2 - 2x| <= a
         Thm 45.7    |x| <= (23/84) V^2 + (101/28) V,  and the exact LP certificate and optimal point.
"""
import sys, os, math, random
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'n4-stick-link-quarter', 'code'))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'n4-self-lune-9-64', 'code'))
from check_identities import det4, sg, lk_S3, arc_tri, neg, Degenerate   # Addendum 43 primitives
from check_self_lune import quantities, check as check44                  # Addendum 44 quantities and checks

def side(G, j, v):
    V = len(G); s = det4([G[j-1], G[j], G[(j+1) % V], v])
    if s == 0: raise Degenerate
    return sg(s)

def AB(G, j):
    V = len(G); A = B = 0
    for i in range(V):
        if i in ((j-2) % V, (j-1) % V, j, (j+1) % V): continue
        if side(G, j, G[i]) != side(G, j, G[(i+1) % V]): A += 1
        else: B += 1
    return A, B

def beta(G, j, H):
    """edges of the closed polygon H strictly crossing P_j; edges with an endpoint on P_j are skipped"""
    V = len(G); on = {G[j-1], G[j], G[(j+1) % V]}; c = 0
    for k in range(len(H)):
        u, v = H[k], H[(k+1) % len(H)]
        if u in on or v in on: continue
        if side(G, j, u) != side(G, j, v): c += 1
    return c

def I_tri(H, T):
    return sum(arc_tri(H[k], H[(k+1) % len(H)], *T) for k in range(len(H)))

def skip_quantities(G):
    V = len(G)
    x = lk_S3(G, neg(G))
    G2 = [G[(2*k) % V] for k in range(V)] if V % 2 else None
    if V % 2 == 0:
        ev, od = G[0::2], G[1::2]
        x2 = lk_S3(G, neg(ev)) + lk_S3(G, neg(od))
        xe, xo = lk_S3(ev, neg(ev)), lk_S3(od, neg(od)); sigma = xe + xo
        halves = {}
        for j in range(V): halves[j] = ev if j % 2 == 1 else od   # [p_{j-1}, p_{j+1}] is an edge of ev iff j is odd
    else:
        x2 = lk_S3(G, neg(G2)); xe = xo = None; sigma = lk_S3(G2, neg(G2))
        halves = {j: G2 for j in range(V)}
    m = 0; mu = []; bet = []
    for j in range(V):
        T = tuple(tuple(-c for c in G[i % V]) for i in (j-1, j, j+1))
        m += I_tri(halves[j], T)
        A, B = AB(G, j); mu.append(min(A, B)); bet.append(beta(G, j, halves[j]))
    return dict(V=V, x=x, x2=x2, sigma=sigma, xe=xe, xo=xo, m=m, mu=mu, beta=bet)

SIGN = {}
def check(G, rng):
    s = skip_quantities(G); V = s['V']; Smu = sum(s['mu'])
    par = V % 2
    # Lemma 45.2 (sign convention of the triangle term fixed once, then required to hold everywhere)
    if par == 0: lhs, rhs = s['x2'] - s['sigma'], s['m']
    else:        lhs, rhs = 2*s['x2'] - s['sigma'], s['m']
    if rhs != 0 and par not in SIGN: SIGN[par] = 1 if lhs == rhs else -1
    assert lhs == SIGN.get(par, 1) * rhs or (rhs == 0 and lhs == 0), ("skip splitting fails", s)
    # Lemma 45.3
    for j in range(V): assert s['beta'][j] <= (2 if par else 1) * s['mu'][j], ("budget", s)
    if par == 0: assert abs(s['m']) <= F(Smu, 2) + F(V, 2), ("m bound", s)
    else:        assert abs(s['m']) <= Smu + V, ("m bound", s)
    # Corollary 45.5 for the half-polygons / G2, with the vertex planes of G
    if par == 0:
        n = V // 2
        for H, J in ((s['xe'], range(1, V, 2)), (s['xo'], range(0, V, 2))):
            bs = [s['beta'][j] for j in J]
            assert abs(H) <= F(sum(bs), 2) + F(n * min(bs), 2) + 3 * n, ("Q' fails", s)
    else:
        assert abs(s['sigma']) <= F(sum(s['beta']), 2) + F(V * min(s['beta']), 2) + 5 * V, ("Q' fails", s)
    # Theorem 45.6
    if par == 0:
        assert abs(s['sigma']) <= Smu + 3 * V
        assert abs(s['x2']) <= F(3 * Smu, 2) + F(7 * V, 2)
    else:
        assert abs(s['x2']) <= F(3 * Smu, 2) + 3 * V
    q = quantities(G, rng)
    if q is None: return None
    check44(q)                                   # Addendum 44's identities and inequalities on the same polygon
    assert q['x'] == s['x']
    assert abs(s['x2'] - 2 * s['x']) <= q['a'], ("Prop 45.1 fails", s, q)
    b = q['b']
    assert abs(s['x2']) <= 3 * b + F(7 * V, 2)
    assert abs(s['x']) <= F(23, 84) * V * V + F(101, 28) * V
    return dict(V=V, x=s['x'], x2=s['x2'], sigma=s['sigma'], m=s['m'], Smu=Smu, b=b, a=q['a'],
                ex_x2=abs(s['x2']) - (F(3 * Smu, 2) + F(7 * V, 2) if par == 0 else F(3 * Smu, 2) + 3 * V),
                ex_x=abs(s['x']) - (F(23, 84) * V * V + F(101, 28) * V))

def screw(V, al, be, S=10**4):
    return [tuple(round(S * f(m * 2 * math.pi * k / V)) for m in (al, be) for f in (math.cos, math.sin)) for k in range(V)]

def jitter(G, rng, e=3): return [tuple(c + rng.randint(-e, e) for c in p) for p in G]

def lp_certificate():
    """Leading-order LP (coefficients of V^2; O(V) terms dropped): variables x, y, z, w = |w~|/2, a, b, x2."""
    x, y, z, w, a, b, x2 = F(23, 84), F(1, 28), F(1, 14), F(1, 21), F(10, 21), F(1, 42), F(1, 14)
    cons = {
        "(I)  |2x-2y| <= a":       abs(2*x - 2*y) <= a,
        "(I)  |2x-z| <= a":        abs(2*x - z) <= a,
        "(II) |2z-w~| <= 2b":      abs(2*z - 2*w) <= 2*b,
        "(III) x+y+2z+w~/2 <= 1/2": x + y + 2*z + w <= F(1, 2),
        "a+b <= 1/2":              a + b <= F(1, 2),
        "|x2-2x| <= a":            abs(x2 - 2*x) <= a,
        "|x2| <= 3b":              abs(x2) <= 3*b,
        "a, b >= 0":               a >= 0 and b >= 0,
    }
    for k, ok in cons.items(): assert ok, k
    # dual: 4 x (Theorem 44.5: 8x <= N0 + 7a/2 + b + 35V) + 5 x (2x <= a + x2 <= a + 3b + 7V/2)
    #   42x <= 4 N0 + 19(a+b) + (4*35 + 5*7/2) V,  N0 = V(V-3)/2,  a+b <= V^2/2
    lead = 4 * F(1, 2) + 19 * F(1, 2); lin = 4 * F(-3, 2) + 4 * 35 + 5 * F(7, 2)
    assert lead / 42 == F(23, 84) and lin / 42 == F(101, 28)
    return x

def main():
    rng = random.Random(2026_12_19_45)
    print("Leading-order LP: feasible point x = %s attains the certified bound 23/84; kappa <= 23/168" % lp_certificate())
    print("torus records (jittered +-3 on scale 10^4): V, x, x2, sigma (or x(G2)), m, sum mu, b")
    for V in range(7, 22, 2):
        r = check(jitter(screw(V, (V-1)//2, (V-3)//2), rng), rng)
        print(f"  V={V}: x={r['x']}, x2={r['x2']}, x(G2)={r['sigma']}, m={r['m']}, sum mu={r['Smu']}, b={r['b']}")
    print("even screws (V/2-1, V/2-2): V, x, x2, sigma, m, sum mu, b")
    for V in range(8, 21, 2):
        r = check(jitter(screw(V, V//2 - 1, V//2 - 2), rng), rng)
        if r: print(f"  V={V}: x={r['x']}, x2={r['x2']}, sigma={r['sigma']}, m={r['m']}, sum mu={r['Smu']}, b={r['b']}")
    n = 0; mx2 = mxx = None
    for _ in range(400):
        V = rng.randint(6, 16)
        G = [tuple(rng.randint(-10**4, 10**4) for _ in range(4)) for _ in range(V)]
        try: r = check(G, rng)
        except Degenerate: continue
        if r is None: continue
        n += 1
        mx2 = r['ex_x2'] if mx2 is None else max(mx2, r['ex_x2']); mxx = r['ex_x'] if mxx is None else max(mxx, r['ex_x'])
    print(f"random polygons V = 6..16: {n} checked; Lemmas 45.2-45.3, Cor. 45.5, Thm 45.6, Prop 45.1, Thm 45.7 and "
          f"Addendum 44's checks held in all; max excess over Thm 45.6 {float(mx2)}, over Thm 45.7 {float(mxx):.2f}")
    print("sign convention of the triangle term:", SIGN)
    assert SIGN == {0: 1, 1: 1}, SIGN
    print("ALL CHECKS PASSED")

if __name__ == '__main__':
    main()
