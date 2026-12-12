"""P377 Lemma I (interval formula), finite exact check.
Local LP of one face cycle of length m (3 <= m <= 6) with facet weights w in {-1,0,1}^m:
    max sum_e w_e eta_e  s.t. |eta_e| <= 1 and |eta_a - eta_b + eta_c - eta_d| <= 2 for every cyclically ordered 4-subset (a,b,c,d).
Claim: value = 2 * (max cyclic-interval sum of w, empty interval allowed) - (total of w), except for m = 6 and w fully alternating
(w = +-(1,-1,1,-1,1,-1)) where the LP gives 3 and the formula gives 2.  Also: the formula is exactly the max over +-1 patterns with
at most 2 sign changes, and every LP optimum is a multiple of 1/2.
usage: python3 lemmaI377.py OUT.log"""
import sys, itertools
import numpy as np
from scipy.optimize import linprog
ARGV = list(sys.argv)

def lp_value(w):
    m = len(w)
    A = []; b = []
    for sub in itertools.combinations(range(m), 4):
        row = np.zeros(m)
        for p, s in enumerate(sub): row[s] = (-1) ** p
        A.append(row); b.append(2); A.append(-row); b.append(2)
    if A:
        res = linprog(-np.array(w, float), A_ub=np.array(A), b_ub=np.array(b), bounds=[(-1, 1)] * m, method='highs')
    else:
        res = linprog(-np.array(w, float), bounds=[(-1, 1)] * m, method='highs')
    assert res.status == 0
    return -res.fun

def interval_formula(w):
    m = len(w); best = 0
    for i in range(m):
        for L in range(1, m + 1):
            best = max(best, sum(w[(i + j) % m] for j in range(L)))
    return 2 * best - sum(w)

def twochange_max(w):
    """max over sign patterns eta in {+-1}^m with at most 2 cyclic sign changes"""
    m = len(w); best = -10 ** 9
    for eta in itertools.product([-1, 1], repeat=m):
        ch = sum(eta[i] != eta[(i + 1) % m] for i in range(m))
        if ch <= 2: best = max(best, sum(a * b for a, b in zip(w, eta)))
    return best

def main():
    out = open(sys.argv[1], 'w'); out.write('# command: python3 %s\n' % ' '.join(ARGV))
    tot = 0; exc = []; half = 0
    for m in range(3, 7):
        for w in itertools.product([-1, 0, 1], repeat=m):
            v = lp_value(w); f = interval_formula(w); t = twochange_max(w); tot += 1
            assert abs(f - t) < 1e-9, (w, f, t)
            if abs(2 * v - round(2 * v)) > 1e-7: half += 1
            if abs(v - f) > 1e-7: exc.append((m, w, round(v, 4), f))
    out.write('weight vectors tested (m = 3..6, w in {-1,0,1}^m): %d\n' % tot)
    out.write('formula = max over <=2-change sign patterns: always (asserted)\n')
    out.write('LP optimum not a multiple of 1/2: %d\n' % half)
    out.write('LP != formula: %d cases\n' % len(exc))
    for e in exc: out.write('  m=%d w=%s LP=%s formula=%s\n' % e)
    out.close(); print(open(sys.argv[1]).read())

if __name__ == '__main__':
    main()
