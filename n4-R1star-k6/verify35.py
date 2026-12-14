"""verify35.py -- reruns the exact checks behind the thirty-fifth addendum (n4-R1star-k6) that need no SAT solver.
Python 3 only (standard library); a few seconds. Run from this folder:  python3 -I verify35.py
  1. Proposition 35.4: the three S-rule witnesses in data/S_rule_real_counterexamples.json, from the definitions, in exact integer
     arithmetic: every 3x3 and 4x4 minor nonzero, the vectors have the stated chirotope (mask), and U, A, Z, A + Z as in the table.
  2. B(n) = sum_{j=3..n} ceil((j-2)/2) = sum_{j=3..n} floor((j-1)/2) = floor((n-1)^2/4) for n <= 200; B(12) = 30, B(13) = 36;
     tau(12) = 40, tau(13) = 47.
  3. Lemma 35.5, step 2: for every crossing pair, iota * eta = sign det(P_{i-1}, P_i, P_{j-1}, P_j) with P_x = (g_x, h_x), on the three
     witnesses and on 300 random integer paths with random integer heights.
  4. Remark 35.7 (UNREVIEWED): the (SUB) sub-table witnesses in data/SUB_real_witnesses.json: the sum of iota * eta over the sub-table T'
     is 10 > B(7) = 9 for real heights.
The SAT results (Theorems 35.1-35.3) are rerun by the code in code/p442/ and referee/referee-batch25-2026-12-14.zip (see README §8).
"""
import itertools, json, random
from fractions import Fraction as Fr
from math import comb

ok = True
def report(name, cond, detail=''):
    global ok
    ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + name + (('  ' + detail) if detail else ''), flush=True)

def det3(a, b, c): return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])
def det4(r): return sum((-1) ** j * r[0][j] * det3(*[[x[k] for k in range(4) if k != j] for x in r[1:]]) for j in range(4))
def sg(x): return (x > 0) - (x < 0)

def crossing(G, i, j):
    """(crossing?, iota, alpha) for the pair (i, j) of the path G"""
    a, b, c, d = G[i - 1], G[i], G[j - 1], G[j]
    lam = [det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c)]
    if any(x == 0 for x in lam) or len({sg(x) for x in lam}) > 1: return False, 0, None
    s = sg(lam[0]); return True, -s, [s * x for x in lam]

# 1. the S-rule witnesses
W = json.load(open('data/S_rule_real_counterexamples.json'))
table = {'0x5695aa9735a154ac595a9d4aca66ca': (10, 17, 8, 7), '0x56a5aab535a554ac594a9d5acaaec7': (10, 17, 8, 8),
         '0x9292ad68b536d52974aca56a552a7a560b5394ad5': (11, 18, 9, 8)}
for w in W:
    N = w['N']; n = N - 1; G = [tuple(int(v) for v in r) for r in w['G']]; h = [Fr(v) for v in w['h']]
    P = [G[x] + (h[x],) for x in range(N)]
    minors3 = all(det3(*[G[x] for x in t]) != 0 for t in itertools.combinations(range(N), 3))
    minors4 = all(det4([P[x] for x in S]) != 0 for S in itertools.combinations(range(N), 4))
    m = 0
    for a, b, c in itertools.combinations(range(N), 3):
        if det3(G[a], G[b], G[c]) < 0: m |= 1 << (comb(c, 3) + comb(b, 2) + a)
    def X(vs):
        tot = 0; U = 0
        for p in range(1, len(vs)):
            for q in range(p + 2, len(vs)):
                Gs = [G[vs[p - 1]], G[vs[p]], G[vs[q - 1]], G[vs[q]]]
                cr, iota, alpha = crossing(Gs, 1, 3)
                if cr:
                    U += 1; tot += iota * sg(sum(al * hh for al, hh in zip(alpha, [h[vs[p - 1]], h[vs[p]], h[vs[q - 1]], h[vs[q]]])))
        return tot, U
    full, U = X(list(range(N))); A = full - X([x for x in range(N) if x not in (0, 1)])[0]; Z = full - X([x for x in range(N) if x not in (n - 1, n)])[0]
    exp = table.get(w['mask'])
    report('1 S-rule witness N = %d %s...' % (N, w['mask'][:12]),
           minors3 and minors4 and hex(m) == w['mask'] and exp == (N, U, A, Z) and A + Z > 2 * (n - 2),
           'U %d A %d Z %d A+Z %d > 2(n-2) = %d; heights integer: %s' % (U, A, Z, A + Z, 2 * (n - 2), all(x.denominator == 1 for x in h)))

# 2. B(n)
def B(n): return sum(-(-(j - 2) // 2) for j in range(3, n + 1))
report('2 B(n) forms', all(B(n) == sum((j - 1) // 2 for j in range(3, n + 1)) == (n - 1) ** 2 // 4 for n in range(2, 201))
       and B(12) == 30 and B(13) == 36 and B(12) + 10 == 40 and B(13) + 11 == 47, 'B(12) = %d, B(13) = %d' % (B(12), B(13)))

# 3. the sign identity of Lemma 35.5
random.seed(35); cases = [([tuple(int(v) for v in r) for r in w['G']], [int(v) for v in w['h']]) for w in W]
for _ in range(300):
    N = random.randint(6, 12)
    cases.append(([tuple(random.randint(-50, 50) for _ in range(3)) for _ in range(N)], [random.randint(-10 ** 4, 10 ** 4) for _ in range(N)]))
checked = bad = 0
for G, h in cases:
    for i in range(1, len(G)):
        for j in range(i + 2, len(G)):
            cr, iota, alpha = crossing(G, i, j)
            if not cr: continue
            l = sum(al * h[x] for al, x in zip(alpha, (i - 1, i, j - 1, j)))
            D = det4([G[x] + (h[x],) for x in (i - 1, i, j - 1, j)])
            if l == 0 or D == 0: continue
            checked += 1; bad += iota * sg(l) != sg(D)
report('3 iota*eta = sign det4 (Lemma 35.5)', bad == 0 and checked > 500, '%d crossing pairs, %d mismatches' % (checked, bad))

# 4. (SUB) witnesses (Remark 35.7, unreviewed)
for s in json.load(open('data/SUB_real_witnesses.json')):
    e = s['example']; G = [tuple(Fr(v) for v in r) for r in e['G']]; h = [Fr(v) for v in e['h']]
    tot = cnt = 0
    for i, j in s['Tprime']:
        cr, iota, alpha = crossing(G, i, j)
        if cr:
            cnt += 1; tot += iota * sg(sum(al * h[x] for al, x in zip(alpha, (i - 1, i, j - 1, j))))
    report("4 (SUB) sub-table %s..." % str(s['Tprime'][:2]), cnt == 10 and tot == 10 > 9, "crossing in T' %d, sum %d > B(7) = 9" % (cnt, tot))

print('ALL PASS' if ok else 'SOME CHECK FAILED')
