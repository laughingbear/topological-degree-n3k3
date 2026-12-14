"""verify34.py -- reruns the exact checks behind the thirty-fourth addendum (n4-gadgets-and-saturation) that need no LP solver.
Python 3 (plus numpy for check 3, which runs the batch-22 referee's own script).  Run from this folder:  python3 verify34.py
  1. Every realisation in data/realisations.json: the integer vectors give exactly the stated mask (sign of every 3x3 determinant, none
     zero).  Mask convention: triple a < b < c at bit C(c,3) + C(b,2) + a; bit 1 means chi(a,b,c) = -1.  This covers the four (D-end)
     counterexamples, the four (FB) counterexamples, the three (DEG) counterexamples and four of the 69 C_max counterexamples.  It also
     checks the crossing-pair count U and the end-band sizes a_L, a_R stated for each.
  2. The family C_t (Proposition 34.8a): for N = 6, 8, ..., 24 and every t, the vectors g_i = (-1)^i (1, x_i, x_i^2), x = position in the
     circular order 0..2t, n, n-1, ..., 2t+1, give crossing table T_t and U = k^2, and the k members are distinct.
  3. Theorem 34.8 (Theorem S): the batch-22 referee's abstract check over all 448 six-set types and 16 domino types (code/thmS/, copied
     unchanged from referee/referee-batch22-2026-12-13.zip) prints "THEOREM S finite check: PASS".
Freeness of the counterexamples, the LP values and the enumerations are rerun by the referees' own code in referee/*.zip.
"""
import os, sys, json, itertools, subprocess
from math import comb
H = os.path.dirname(os.path.abspath(__file__)); ok = True
def report(name, cond, detail=''):
    global ok
    ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + name + (('  ' + detail) if detail else ''), flush=True)
def det3(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])
def mask_of(G):
    m = 0; zero = 0
    for a, b, c in itertools.combinations(range(len(G)), 3):
        d = det3(G[a], G[b], G[c]); zero += d == 0
        if d < 0: m |= 1 << (comb(c, 3) + comb(b, 2) + a)
    return m, zero
def crossing(G):
    N = len(G); out = []
    for i in range(1, N):
        for j in range(i + 2, N):
            a, b, c, d = (G[x] for x in (i - 1, i, j - 1, j))
            dep = (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))
            if all(x > 0 for x in dep) or all(x < 0 for x in dep): out.append((i, j))
    return out

# 1. realisations
R = json.load(open(os.path.join(H, 'data', 'realisations.json')))
for r in R:
    G = r['vectors']; N = len(G); n = N - 1; m, zero = mask_of(G); T = crossing(G)
    aL = sum(1 for i, j in T if i <= 2); aR = sum(1 for i, j in T if j >= n - 1)
    good = zero == 0 and m == int(r['mask'], 16) and (len(T) in r['U'] if isinstance(r['U'], list) else len(T) == r['U']) and (r['aLaR'] is None or [aL, aR] == r['aLaR'])
    report('1 %-9s N = %2d %s' % (r['claim'], N, r['mask'][:22]), good, 'U = %d, a_L = %d, a_R = %d' % (len(T), aL, aR))

# 2. the family C_t
allgood = True; cnt = 0
for N in range(6, 25, 2):
    k = (N - 2) // 2; n = N - 1; masks = set()
    for t in range(k):
        order = list(range(0, 2 * t + 1)) + list(range(n, 2 * t, -1)); x = {lab: p for p, lab in enumerate(order)}
        G = [[(-1) ** i * v for v in (1, x[i], x[i] ** 2)] for i in range(N)]
        T = set(crossing(G)); m, zero = mask_of(G); masks.add(m); cnt += 1
        exp = {(i, j) for i in range(1, N) for j in range(i + 2, N) if ((j - i) % 2 == 0) != (i <= 2 * t and j >= 2 * t + 2)}
        allgood &= zero == 0 and T == exp and len(T) == k * k
    allgood &= len(masks) == k
report('2 C_t has table T_t and U = k^2, N = 6..24', allgood, '%d members' % cnt)

# 3. Theorem S
p = subprocess.run([sys.executable, 'item2_types.py'], cwd=os.path.join(H, 'code', 'thmS'), capture_output=True, text=True)
report('3 Theorem S abstract type check (batch-22 referee code)', 'THEOREM S finite check: PASS' in p.stdout,
       (p.stdout.strip().splitlines() or ['(no output) ' + p.stderr[-200:]])[-1])
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
