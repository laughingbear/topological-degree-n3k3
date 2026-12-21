"""Addendum 48, section 6.7: checks on exact screws with the certified linking code (lkd.c / lkw.py).

Build the library first:   gcc -O2 -shared -fPIC -o lkd.so lkd.c -lm
Run from this directory:   python3 check_addendum48.py > ../logs/check_addendum48.log

Screw P(V; a, b): vertices (cos a t, sin a t, cos b t, sin b t), t = 2 pi j / V.  x(P) = lk(P, AP).
lkw.lk raises Deg (-> None via safe) when the two curves touch or no clean evaluation exists.
D (torus double points) is computed in float64 and is NOT certified.
"""
import sys, os, math, cmath, csv, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lkw
from lkw import screw, safe

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')


def test1():
    """Adjacent screws P(V; r, r+1), 1 <= r, r+1 < V/2, V = 5..80: disjoint from antipode, x = r(r+1)."""
    bad, deg, n = [], [], 0
    for V in range(5, 81):
        for r in range(1, V):
            if 2 * (r + 1) >= V:
                break
            xv = safe(lkw.x, screw(V, r, r + 1)); n += 1
            if xv is None: deg.append((V, r))
            elif xv != r * (r + 1): bad.append((V, r, xv))
    print('TEST 1  adjacent screws V=5..80: cases', n, '| not certified disjoint:', deg, '| x != r(r+1):', bad)
    print('        Gamma_k exact, k=11..20:', [(k, safe(lkw.x, screw(4 * k, k, k + 1))) for k in range(11, 21)])
    print('        record screws, even V=6..80, x == (n-1)(n-2):',
          all(safe(lkw.x, screw(V, V // 2 - 1, V // 2 - 2)) == (V // 2 - 1) * (V // 2 - 2) for V in range(6, 81, 2)))
    print('        x(M_5) =', safe(lkw.x, screw(5, 1, 2)))


def test2():
    """x <= rs and residues of rs - x on the batch 91 scan (signed x, 1 <= r < s < V/2, V = 7..40)."""
    rows = json.load(open(os.path.join(DATA, 'screw_scan_V7_40_signed.json')))
    dis = [R for R in rows if R['x'] is not None and not R['coinc']]
    viol = [(R['V'], R['r'], R['s'], R['x']) for R in dis if R['x'] > R['r'] * R['s']]
    m2V = sum(1 for R in dis if (R['r'] * R['s'] - R['x']) % (2 * R['V']) == 0)
    mV = sum(1 for R in dis if (R['r'] * R['s'] - R['x']) % (2 * R['V']) == R['V'])
    oddodd = sum(1 for R in dis if R['V'] % 2 and R['r'] % 2 and R['s'] % 2)
    print('TEST 2  scan: disjoint screws', len(dis), '| x > rs:', viol, '| rs-x = 0 mod 2V:', m2V,
          '| rs-x = V mod 2V:', mV, '| V odd and r,s odd:', oddodd)


def test3():
    """Twists of adjacent screws, V = 10..120 even, 2 <= rho < n/2: x2(Gamma*) = 2 rho (rho-1)."""
    bad, deg, n3 = [], [], 0
    for V in range(10, 122, 2):
        n = V // 2
        for rho in range(2, n):
            if 2 * rho >= n:
                break
            T = screw(V, n - rho, n - rho + 1).twist(); H, Q = T.halves()
            a = safe(lkw.lk, T, H.neg()); b = safe(lkw.lk, T, Q.neg()); n3 += 1
            if a is None or b is None: deg.append((V, rho))
            elif a + b != 2 * rho * (rho - 1): bad.append((V, rho, a + b))
    print('TEST 3  twists V=10..120, 2<=rho<n/2: cases', n3, '| not certified disjoint:', deg, '| x2 != 2rho(rho-1):', bad)


def test4():
    """Twists of the exact P(4k; k, k+1), k = 2..20."""
    print('TEST 4  Gamma_k*: (k, x(G*), lk(G*,AH), lk(G*,AQ), x(H), x(Q))   None = curves touch')
    for k in range(2, 21):
        T = screw(4 * k, k, k + 1).twist(); H, Q = T.halves()
        print('        ', (k, safe(lkw.x, T), safe(lkw.lk, T, H.neg()), safe(lkw.lk, T, Q.neg()),
                           safe(lkw.x, H), safe(lkw.x, Q)), 'k(k-1) =', k * (k - 1))


def torusD(V, a, b, e=1e-7):
    """Number of unordered coincidences of the torus projections (arg z, arg w) of P and AP (z: frequency a, w: b).
    Edge 0 of P against every edge of AP; edges half-open, so a hit at a vertex is counted once.  float64."""
    Z = [cmath.exp(2j * math.pi * a * j / V) for j in range(V + 1)]
    W = [cmath.exp(2j * math.pi * b * j / V) for j in range(V + 1)]
    z0, dz = Z[0], Z[1] - Z[0]; w0, dw = W[0], W[1] - W[0]; cnt = 0; vert = 0
    for k in range(V):
        y0, dy = -Z[k], -(Z[k + 1] - Z[k]); v0, dv = -W[k], -(W[k + 1] - W[k])
        # Im((z0+u dz) conj(y0+v dy)) = A0 + A1 u + A2 v + A3 u v ; same with w for B
        A = [(z0 * y0.conjugate()).imag, (dz * y0.conjugate()).imag, (z0 * dy.conjugate()).imag, (dz * dy.conjugate()).imag]
        B = [(w0 * v0.conjugate()).imag, (dw * v0.conjugate()).imag, (w0 * dv.conjugate()).imag, (dw * dv.conjugate()).imag]
        c2 = B[2] * A[3] - B[3] * A[2]; c1 = B[0] * A[3] + B[2] * A[1] - B[1] * A[2] - B[3] * A[0]; c0 = B[0] * A[1] - B[1] * A[0]
        roots = []
        if abs(c2) < 1e-13:
            if abs(c1) > 1e-13: roots = [-c0 / c1]
        else:
            disc = c1 * c1 - 4 * c2 * c0
            if abs(disc) < 1e-11: roots = [-c1 / (2 * c2)]
            elif disc > 0:
                s = math.sqrt(disc); roots = [(-c1 + s) / (2 * c2), (-c1 - s) / (2 * c2)]
        for v in roots:
            den = A[1] + A[3] * v
            if abs(den) < 1e-12: continue
            u = -(A[0] + A[2] * v) / den
            if -e <= u < 1 - e and -e <= v < 1 - e:
                zz = (z0 + u * dz) * (y0 + v * dy).conjugate(); ww = (w0 + u * dw) * (v0 + v * dv).conjugate()
                if zz.real > 0 and ww.real > 0:
                    cnt += 1
                    if abs(u) < e or abs(v) < e: vert += 1
    return V * cnt / 2, V * vert / 2


def test5():
    """Families P(V; r, r+2), P(V; r, r+3), V = 7..60; writes data/screws_r_r2_and_r_r3_V7_60.csv."""
    print('TEST 5  calibration of D on (18;5,8), (14;2,6), (30;4,12), (40;18,19):',
          [torusD(*t)[0] for t in [(18, 5, 8), (14, 2, 6), (30, 4, 12), (40, 18, 19)]])
    rows = []
    for d in (2, 3):
        for V in range(7, 61):
            for r in range(1, V):
                s = r + d
                if 2 * s >= V: break
                P = screw(V, r, s); xv = safe(lkw.x, P); D, Dv = torusD(V, r, s)
                R = dict(d=d, V=V, r=r, s=s, rs=r * s, x=xv, D=D, D_at_vertices=Dv,
                         x_plus_D_minus_rs=(None if xv is None else xv + D - r * s),
                         t=(None if xv is None else (r * s - xv) / V), gcd=math.gcd(r, s), v2eq=((r & -r) == (s & -s)),
                         xstar=None, x2star=None, J1=None)
                if V % 2 == 0:
                    T = P.twist(); H, Q = T.halves()
                    R['xstar'] = safe(lkw.x, T); a = safe(lkw.lk, T, H.neg()); b = safe(lkw.lk, T, Q.neg())
                    R['x2star'] = None if (a is None or b is None) else a + b
                    if xv is not None and R['x2star'] is not None: R['J1'] = abs(xv + R['x2star']) - V * V / 4
                rows.append(R)
    keys = ['d', 'V', 'r', 's', 'rs', 'x', 'D', 'D_at_vertices', 'x_plus_D_minus_rs', 't', 'gcd', 'v2eq', 'xstar', 'x2star', 'J1']
    with open(os.path.join(DATA, 'screws_r_r2_and_r_r3_V7_60.csv'), 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=keys); w.writeheader()
        for R in rows: w.writerow(R)
    for d in (2, 3):
        S = [R for R in rows if R['d'] == d]; dis = [R for R in S if R['x'] is not None]
        ts = {}
        for R in dis: ts[R['t']] = ts.get(R['t'], 0) + 1
        ok = [R for R in S if R['J1'] is not None]
        ne = [R for R in dis if R['x'] != R['rs'] and not R['v2eq']]
        print('        s=r+%d: screws %d | certified disjoint %d | x = rs - D on %d | x > rs on %d | t=(rs-x)/V counts %s'
              % (d, len(S), len(dis), sum(1 for R in dis if R['x_plus_D_minus_rs'] == 0), sum(1 for R in dis if R['x'] > R['rs']),
                 sorted(ts.items())))
        print('                 touching/uncertified:', [(R['V'], R['r'], R['s']) for R in S if R['x'] is None][:4], '...' if len(S) - len(dis) > 4 else '',
              '| x != rs with different 2-adic valuations: %d, first %s, V odd in all: %s'
              % (len(ne), (ne[0]['V'], ne[0]['r'], ne[0]['s'], ne[0]['x']) if ne else None, all(R['V'] % 2 for R in ne)))
        print('                 certified twists %d | max of |x + x2(Gamma*)| - V^2/4 = %s' % (len(ok), max(R['J1'] for R in ok)))


if __name__ == '__main__':
    test1(); test2(); test3(); test4(); test5()
