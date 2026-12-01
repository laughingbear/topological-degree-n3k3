# Referee's independent test of Claim C1:  2*deg = p*q + J,  J = sum over LOW antipodal crossings of
#   eps(s,t) = sign(theta'(s) phi'(t) - phi'(s) theta'(t)).
# Integer maps, integer frames, exact integer winding numbers, quadratic roots in 60-digit decimals.
# Also reports the three "wrong" conventions (high instead of low; opposite sign) to show the data discriminate.
import sys, json, random, itertools, collections
from decimal import Decimal, getcontext
from fractions import Fraction
sys.path.insert(0, '/home/claude/ref')
from td import *
getcontext().prec = 60
D = sys.argv[1]; NFR = int(sys.argv[2]) if len(sys.argv) > 2 else 20
rng = random.Random(777)

def cr(a, b): return a[0] * b[1] - a[1] * b[0]
def dt(a, b): return a[0] * b[0] + a[1] * b[1]

def winding_exact(P):
    """Winding number about 0 of closed integer polygon P (list of (x,y)); None if not generic."""
    n = len(P); w = 0
    for i in range(n):
        a, b = P[i], P[(i + 1) % n]
        if a[1] == 0: return None
        c = cr(a, b)
        if c == 0: return None if dt(a, b) <= 0 else None   # edge on a line through 0: treat as non-generic
        if (a[1] < 0) != (b[1] < 0):
            # edge crosses the x-axis at x* = cr(a,b)/(b_y-a_y) ... sign of x*: x* = (a_x b_y - b_x a_y)/(b_y - a_y)
            xs = c * (1 if b[1] - a[1] > 0 else -1)
            if xs > 0: w += 1 if b[1] > a[1] else -1
    return w

def pqJ(Z):
    """Z: list of V integer 4-vectors (already in the frame). Returns (p,q,J_low,J_high,ncross) or None if non-generic."""
    V = len(Z)
    z1 = [(z[0], z[1]) for z in Z]; z2 = [(z[2], z[3]) for z in Z]
    p = winding_exact(z1); q = winding_exact(z2)
    if p is None or q is None: return None
    Jl = Jh = n = 0
    for i in range(V):
        a = Z[i]; B = [Z[(i + 1) % V][k] - a[k] for k in range(4)]
        for j in range(i + 1, V):                     # unordered pair of edges; decide low/high afterwards
            c = Z[j]; Dv = [Z[(j + 1) % V][k] - c[k] for k in range(4)]
            # x = a + s B, y = c + t Dv.  cr(z1(x), z1(y)) = f0 + f1 s + f2 t + f3 s t ; same with z2 -> g
            def coef(o):
                A_, B_, C_, D_ = a[o:o + 2], B[o:o + 2], c[o:o + 2], Dv[o:o + 2]
                return cr(A_, C_), cr(B_, C_), cr(A_, D_), cr(B_, D_)
            f = coef(0); g = coef(2)
            # eliminate t:  (f0 + f1 s)(g2 + g3 s) - (g0 + g1 s)(f2 + f3 s) = 0
            qa = f[1] * g[3] - g[1] * f[3]
            qb = f[0] * g[3] + f[1] * g[2] - g[0] * f[3] - g[1] * f[2]
            qc = f[0] * g[2] - g[0] * f[2]
            roots = []
            if qa == 0:
                if qb == 0:
                    if qc == 0: return None
                    continue
                roots = [Decimal(-qc) / Decimal(qb)]
            else:
                disc = qb * qb - 4 * qa * qc
                if disc < 0: continue
                if disc == 0: return None
                sq = Decimal(disc).sqrt()
                roots = [(Decimal(-qb) + sq) / (2 * qa), (Decimal(-qb) - sq) / (2 * qa)]
            for s in roots:
                tiny = Decimal('1e-25')
                if not (-tiny < s < 1 + tiny): continue
                den = f[2] + f[3] * s
                if abs(den) < tiny: return None
                t = -(f[0] + f[1] * s) / den
                if not (-tiny < t < 1 + tiny): continue
                x = [a[k] + s * B[k] for k in range(4)]; y = [c[k] + t * Dv[k] for k in range(4)]
                edge_case = abs(s) < tiny or abs(s - 1) < tiny or abs(t) < tiny or abs(t - 1) < tiny
                if edge_case:
                    # adjacent edges always give the trivial root at the shared vertex (x = y, not antipodal)
                    if dt(x[:2], y[:2]) < 0 and dt(x[2:], y[2:]) < 0: return None
                    continue
                # residual of the second equation (consistency)
                assert abs(cr(x[2:], y[2:])) < Decimal('1e-20') * (1 + abs(dt(x[2:], x[2:]))), "residual"
                if not (dt(x[:2], y[:2]) < 0 and dt(x[2:], y[2:]) < 0): continue     # antipodal, not parallel
                phx = cr(x[:2], B[:2]) / dt(x[:2], x[:2]); thx = cr(x[2:], B[2:]) / dt(x[2:], x[2:])
                phy = cr(y[:2], Dv[:2]) / dt(y[:2], y[:2]); thy = cr(y[2:], Dv[2:]) / dt(y[2:], y[2:])
                e = thx * phy - phx * thy            # eps(s=x, t=y)
                if e == 0: return None
                e = 1 if e > 0 else -1
                rx = dt(x[:2], x[:2]) / dt(x[2:], x[2:]); ry = dt(y[:2], y[:2]) / dt(y[2:], y[2:])
                if rx == ry: return None
                n += 1
                if rx < ry: Jl += e; Jh += -e       # ordered pair (x,y) is low; (y,x) is high with sign -e
                else:        Jl += -e; Jh += e      # ordered pair (y,x) is low with eps(y,x) = -e
    return p, q, Jl, Jh, n

def det4i(g):
    return int(det4(np.array(g, dtype=object)))

if __name__ == '__main__':
    maps = {}
    for f in ('maps.json', 'conjF_counterexamples.json'):
        for k, v in json.load(open(D + '/' + f)).items(): maps[k] = Map(v)
    for V in (7, 9, 10, 11, 13): maps[f'cycint{V}'] = Map(cyc_int(V, 10**4))
    for V in range(5, 15):
        for t in range(6): maps[f'myrnd{V}_{t}'] = rand_map(V, rng, 99)
    tot = collections.Counter()
    for name, m in maps.items():
        deg = m.deg(rng); assert deg == m.deg(rng)
        rows = []
        for _ in range(NFR):
            while True:
                g = [[rng.randint(-7, 7) for _ in range(4)] for _ in range(4)]
                if det4i(g) > 0: break
            Z = [[sum(g[r][k] * int(m.C[i][k]) for k in range(4)) for r in range(4)] for i in range(m.V)]
            res = pqJ(Z)
            if res is None: tot['non-generic frame skipped'] += 1; continue
            p, q, Jl, Jh, n = res
            tot['frames'] += 1
            tot['C1 as claimed (low, eps) ' + ('OK' if 2 * deg == p * q + Jl else 'FAIL')] += 1
            tot['variant: high instead of low holds'] += (2 * deg == p * q + Jh)
            tot['variant: low with -eps holds'] += (2 * deg == p * q - Jl)
            tot['C2 parity J=pq mod 2 ' + ('OK' if (Jl - p * q) % 2 == 0 else 'FAIL')] += 1
            tot['C3 |p|,|q| <= floor((V-1)/2) ' + ('OK' if max(abs(p), abs(q)) <= (m.V - 1) // 2 else 'FAIL')] += 1
            if n == 0: tot['frames with no crossing'] += 1
            tot['frames with J != 0'] += (Jl != 0)
            rows.append((p, q, Jl, n))
        print(name, 'V', m.V, 'deg', deg, rows[:6], flush=True)
    print()
    for k, v in sorted(tot.items()): print(f'{k}: {v}')
