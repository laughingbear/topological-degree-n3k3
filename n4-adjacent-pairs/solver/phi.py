# Defect potential  Phi(N) = |N| b - (deg C - deg C^(N))  on the subsets N of U.  Edges: Phi(N+y) - Phi(N) = b - w_y(C^(N)) >= 0.
# Lemma constraints (each provable by hand):
#   (X)   [Phi(N+y)-Phi(N)] + [Phi(N'+y)-Phi(N')] >= 2b - beta(y, N xor N')          (one fan, two maps; beta from model.py)
#   (ADJ) odd V, x = y+1:  Phi(N+x+y) - Phi(N) >= 2                                  (adjacent pair, section "pair")
# Integer minimum of Phi(U) under these constraints = the best bound on |S(U)| that the lemmas give:  |S(U)| <= h b - min.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-sparse-and-V14', 'solver'))
import itertools, sys, collections, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from model import beta
from gtab import types, load
from functools import lru_cache
def minphi(V, U, use_adj=True, extra=None):
    b = (V - 3) // 2; h = len(U); idx = {}
    subs = [frozenset(c) for r in range(h + 1) for c in itertools.combinations(U, r)]
    for i, N in enumerate(subs): idx[N] = i
    n = len(subs); rows = []; lo = []
    def add(coefs, lb):
        r = np.zeros(n)
        for N, c in coefs: r[idx[N]] += c
        rows.append(r); lo.append(lb)
    @lru_cache(None)
    def bt(y, X): return beta(V, {(x - y) % V for x in X})
    for y in U:
        rest = [x for x in U if x != y]
        Ns = [frozenset(c) for r in range(h) for c in itertools.combinations(rest, r)]
        for N in Ns: add([(N | {y}, 1), (N, -1)], 0)
        for N, N2 in itertools.combinations(Ns, 2):
            add([(N | {y}, 1), (N, -1), (N2 | {y}, 1), (N2, -1)], 2 * b - bt(y, tuple(sorted(N ^ N2))))
    if use_adj and V % 2 == 1:
        for y in U:
            x = (y + 1) % V
            if x in U:
                for r in range(h - 1):
                    for c in itertools.combinations([z for z in U if z not in (x, y)], r):
                        N = frozenset(c); add([(N | {x, y}, 1), (N, -1)], 2)
    if extra: extra(add, idx)
    add([(frozenset(), 1)], 0); A = np.array(rows); lo = np.array(lo, float); ub = np.full(len(lo), np.inf); ub[-1] = 0
    c = np.zeros(n); c[idx[frozenset(U)]] = 1
    res = milp(c, constraints=LinearConstraint(A, lo, ub), integrality=np.ones(n), bounds=Bounds(-np.inf, np.inf))
    return int(round(res.fun)), res
if __name__ == "__main__":
    for V in (9, 11, 13, 15):
        b = (V - 3) // 2
        for h in range(2, min(b + 1, 5) + 1):
            sv = load(V, h); need = h * (h - 1) // 2; c = collections.Counter(); gaps = []
            for U in types(V, h):
                m, _ = minphi(V, U); d = sv.get(U); c['classes'] += 1; c['lemmas give depth law'] += m >= need
                if d is not None:
                    c['survey says depth law'] += d >= need; c['lemma bound = survey'] += m == d; c['lemma bound > survey (ERROR)'] += m > d
                    if m < need <= d: gaps.append((U, m))
            print(f'V={V} h={h} need {need}: {dict(c)}; classes where the survey has the law but the lemmas do not (U, lemma min): {gaps[:6]}{" ..." if len(gaps) > 6 else ""}', flush=True)
