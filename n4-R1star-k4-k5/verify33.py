"""verify33.py -- reruns the small exact checks behind the thirty-third addendum (n4-R1star-k4-k5).  Python 3 only; about a minute.
Run from this folder:  python3 verify33.py
  1. Lemma 33.2 (4-term form), by brute force over every cyclic +-1 sequence of length 4..12: at most two cyclic sign changes  <=>
     |e_p - e_q + e_r - e_s| <= 2 for all positions p < q < r < s.
  2. Uniform rank-3 chirotopes (3-term Grassmann-Pluecker relations) on 5 labels: there are 384; on every one the 5-set has 0 or 2
     positive 4-subsets (Lemma 33.5 (a), count part).
  3. The same on 6 labels, built as one-label extensions of the 384: there are 23,808 (11,904 with chi(012) = +), the number used by the
     exhaustive checks of the thirty-third and thirty-fourth addenda.
  4. B(n) = sum_{j=3..n} ceil((j-2)/2): B(2k+1) = k^2 and B(n) - B(n-2) = n - 2 for n <= 200 (used in Lemma 33.4).
The exhaustive proofs of Theorems 33.9 and 33.10 (SAT levels with DRAT proofs checked by drat-trim, exact LP certificates) are rerun by the
referees' own code in referee/*.zip (batch 20: run_all.sh, which needs drat-trim and CaDiCaL).
"""
import itertools
ok = True
def report(name, cond, detail=''):
    global ok
    ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + name + (('  ' + detail) if detail else ''), flush=True)

# 1. Lemma 33.2
bad = 0; tested = 0
for L in range(4, 13):
    for e in itertools.product((1, -1), repeat=L):
        ch = sum(1 for i in range(L) if e[i] != e[(i + 1) % L])
        rows = all(abs(e[p] - e[q] + e[r] - e[s]) <= 2 for p, q, r, s in itertools.combinations(range(L), 4))
        tested += 1; bad += (ch <= 2) != rows
report('1 Lemma 33.2 (4-term form)', bad == 0, '%d cyclic sequences, lengths 4..12' % tested)

# chirotopes from the 3-term Grassmann-Pluecker relations
def chs(chi, a, b, c):
    t = [a, b, c]; s = 1
    for i in range(3):
        for j in range(2 - i):
            if t[j] > t[j + 1]: t[j], t[j + 1] = t[j + 1], t[j]; s = -s
    return s * chi[tuple(t)]
def gp_ok(chi, labels, must=None):
    for Y in itertools.combinations(labels, 5):
        if must is not None and must not in Y: continue
        for x in Y:
            y = [v for v in Y if v != x]
            t = (chs(chi, x, y[0], y[1]) * chs(chi, x, y[2], y[3]), -chs(chi, x, y[0], y[2]) * chs(chi, x, y[1], y[3]),
                 chs(chi, x, y[0], y[3]) * chs(chi, x, y[1], y[2]))
            if t[0] == t[1] == t[2]: return False
    return True
def positive(chi, S):
    a, b, c, d = S; v = (chi[(b, c, d)], -chi[(a, c, d)], chi[(a, b, d)], -chi[(a, b, c)])
    return v[0] == v[1] == v[2] == v[3]

T5 = list(itertools.combinations(range(5), 3)); C5 = []
for vals in itertools.product((1, -1), repeat=len(T5)):
    chi = dict(zip(T5, vals))
    if gp_ok(chi, range(5)): C5.append(chi)
cnt = [sum(positive(chi, S) for S in itertools.combinations(range(5), 4)) for chi in C5]
report('2 chirotopes on 5 labels; positive 4-subsets per 5-set in {0, 2}', len(C5) == 384 and set(cnt) <= {0, 2},
       '%d chirotopes, counts %s' % (len(C5), sorted(set(cnt))))

# 3. six labels
T6new = [t for t in itertools.combinations(range(6), 3) if 5 in t]; n6 = 0; n6p = 0; l6 = True
for base in C5:
    for vals in itertools.product((1, -1), repeat=len(T6new)):
        chi = dict(base); chi.update(zip(T6new, vals))
        if gp_ok(chi, range(6), must=5):
            n6 += 1; n6p += chi[(0, 1, 2)] == 1
            for Y in itertools.combinations(range(6), 5):
                if sum(positive(chi, S) for S in itertools.combinations(Y, 4)) not in (0, 2): l6 = False
report('3 chirotopes on 6 labels', n6 == 23808 and n6p == 11904 and l6, '%d (%d with chi(012) = +); every 5-set has 0 or 2 positive 4-subsets' % (n6, n6p))

# 4. B(n)
def B(n): return sum((j - 1) // 2 for j in range(3, n + 1))
report('4 B(2k+1) = k^2, B(n) - B(n-2) = n - 2', all(B(2 * k + 1) == k * k for k in range(1, 100)) and all(B(n) - B(n - 2) == n - 2 for n in range(5, 201)))
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
