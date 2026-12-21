"""Batch 92 referee: Theorem A intermediate claim pi(P) cap pi(AP) = empty, P = P(V; r, r+1) with z of frequency r+1.
Edge 0 of P vs edge m of AP.  Angles in units of pi are exact rationals (Fraction).
Coordinates: edge 0 projects to (y - a eps/2, Ybar(y) - b eps/2), y in J = [a eps/2, pi - a eps/2]  (re-derived by referee).
Ybar(y) = y + g(y), g(y) = atan( (K-1) sin y cos y / (1 + (K-1) sin^2 y) ),  K = tan(b eps/2)/tan(a eps/2).
A common point needs X := y - y'' = X0 and Y := Ybar(y) - Ybar(y'') = Y0 where X0, Y0 are the representatives in (-pi, pi]
of (m+1)pi - m a eps and (m+1)pi - m b eps (|X|, |Y| < pi forces the representative).
Method 1 (CF): closed-form range of Y over admissible chords (uses the chord-rise monotonicity, proved by the referee).
Method 2 (BB): lemma-free branch and bound over the chord centre, interval arithmetic, using only that Ybar is increasing
   is NOT needed: g is enclosed directly on interval boxes.
Both in mpmath.iv (rigorous interval arithmetic)."""
from fractions import Fraction as Fr
from mpmath import iv
import sys, json
iv.dps = 30
PI = iv.pi

def F(q): return iv.mpf(q.numerator)/q.denominator

def rep(q):  # q rational (units of pi) -> representative in (-1, 1]
    q = q - 2 * ((q + 1) // 2)  # now in [-1,1)
    if q == -1: q = Fr(1)
    return q

def mk(V, r):
    a2 = V - 2 * r - 2  # 2a
    b2 = a2 + 2
    ae = PI * F(Fr(a2, V))  # a*eps = 2 pi a / V
    be = PI * F(Fr(b2, V))
    K = iv.tan(be / 2) / iv.tan(ae / 2)
    return a2, b2, ae, be, K

def g(y, K):
    s = iv.sin(y); c = iv.cos(y)
    return iv.atan2((K - 1) * s * c / (1 + (K - 1) * s * s), iv.mpf(1))

def Ybar(y, K): return y + g(y, K)

def lt(A, B):  # certified A < B
    return A.b < B.a

def check_CF(V, r):
    """returns (ok, min_margin) ; ok False means a common point could not be excluded"""
    a2, b2, ae, be, K = mk(V, r)
    worst = None
    for m in range(V):
        X = rep(Fr(m + 1) - Fr(m * a2, V)); Y = rep(Fr(m + 1) - Fr(m * b2, V))
        if X < 0: X, Y = -X, -Y
        if X == 0:
            if Y == 0: return (False, ('X=Y=0', m))
            continue
        if X > 1 - Fr(a2, V):  # |X| > pi - a eps : no admissible pair (exact)
            continue
        Xi = PI * F(X); Yi = PI * F(Y)
        lo = PI - 2 * Ybar((PI - Xi) / 2, K)
        hi = Ybar(ae / 2 + Xi, K) - be / 2
        if lt(Yi, lo): mg = lo.a - Yi.b
        elif lt(hi, Yi): mg = Yi.a - hi.b
        else: return (False, ('Y0 in range or uncertified', m, float(X), float(Y)))
        mg = float(mg.a.a) if hasattr(mg.a,"a") else float(mg.a)
        if worst is None or mg < worst[0]: worst = (mg, m)
    return (True, worst)

def check_BB(V, r, maxdepth=40):
    """lemma-free: for each m with admissible X, show Y0 not in {Ybar(c+X/2)-Ybar(c-X/2): c in [a eps/2+X/2, pi-a eps/2-X/2]}"""
    a2, b2, ae, be, K = mk(V, r)
    boxes = 0
    for m in range(V):
        X = rep(Fr(m + 1) - Fr(m * a2, V)); Y = rep(Fr(m + 1) - Fr(m * b2, V))
        if X < 0: X, Y = -X, -Y
        if X == 0:
            if Y == 0: return (False, ('X=Y=0', m))
            continue
        if X > 1 - Fr(a2, V): continue
        Xi = PI * F(X); Yi = PI * F(Y)
        c0 = ae / 2 + Xi / 2; c1 = PI - ae / 2 - Xi / 2
        stack = [(iv.mpf([c0.a, c1.b]), 0)]
        while stack:
            C, d = stack.pop(); boxes += 1
            R = Xi + g(C + Xi / 2, K) - g(C - Xi / 2, K)
            if lt(R, Yi) or lt(Yi, R): continue
            if d >= maxdepth: return (False, ('BB undecided', m, float(X), float(Y)))
            mid = iv.mpf(C.mid)
            stack.append((iv.mpf([C.a, mid.b]), d + 1)); stack.append((iv.mpf([mid.a, C.b]), d + 1))
    return (True, boxes)

if __name__ == '__main__':
    Vmax_cf = int(sys.argv[1]); Vmax_bb = int(sys.argv[2])
    out = []
    for V in range(5, Vmax_cf + 1):
        for r in range(1, V):
            if not (2 * (r + 1) < V): break
            ok, info = check_CF(V, r)
            rec = dict(V=V, r=r, cf=ok, cfinfo=str(info))
            if V <= Vmax_bb:
                ok2, info2 = check_BB(V, r); rec.update(bb=ok2, bbinfo=str(info2))
            out.append(rec)
            if not ok or (V <= Vmax_bb and not rec['bb']): print('FAIL', rec, flush=True)
    json.dump(out, open('thmA_torus.json', 'w'))
    print('cases', len(out), 'CF ok', sum(o['cf'] for o in out), 'BB checked', sum('bb' in o for o in out),
          'BB ok', sum(o.get('bb', False) for o in out))
    # tightest margins relative to eps
    import math
    ms = []
    for o in out:
        if o['cf']:
            mg = eval(o['cfinfo'])
            if mg: ms.append((mg[0] / (2 * math.pi / o['V']), o['V'], o['r'], mg[1]))
    ms.sort(); print('smallest CF margins / eps:', ms[:8])
