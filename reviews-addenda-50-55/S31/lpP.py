# S31: numeric (FLOAT) test of Lemma P. G = diag(lam,lam,lam,mu,nu) (or other spectra), shift ansatz:
# c_k = G^k g, a_i = G^-i h, functional of t(j,k) = y_j G^-k. Row j needs y_j with
#   f_j(t) = y_j G^t g:  = 0 at t = 0, > 0 for 1 <= |t| <= T;   q_j(u) = y_j G^(-j-u) h: = 0 at u = 0, > 0 for 1 <= |u| <= T.
# (Conditions at the b's are dropped: a relaxation, so a bound on feasible rows holds a fortiori.)
# Count feasible j in a range; Lemma P (as re-derived) predicts <= 2 consecutive j when lam, mu, nu distinct positive.
import numpy as np, sys
from scipy.optimize import linprog
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def feasible(diag, g, h, j, T):
    A_eq = [g, diag ** (-j) * h]; A_ub = [];
    for t in list(range(-T, 0)) + list(range(1, T + 1)):
        for row in (diag ** t * g, diag ** (-j - t) * h):
            row = row / np.abs(row).max(); A_ub.append(np.append(-row, 1.0))   # -row.y + s <= 0
    A_eq = [np.append(r / np.abs(r).max(), 0.0) for r in A_eq]
    res = linprog(c=[0] * 5 + [-1], A_ub=A_ub, b_ub=[0] * len(A_ub), A_eq=A_eq, b_eq=[0, 0],
                  bounds=[(-1, 1)] * 5 + [(None, 1)], method='highs')
    return res.status == 0 and -res.fun > 1e-7
def run(kind, trials, T, J=range(-6, 7)):
    hist = {}; bad = 0
    for _ in range(trials):
        if kind == 'E3':
            lam, mu, nu = np.exp(rng.uniform(-1, 1, 3)); diag = np.array([lam, lam, lam, mu, nu])
        else:
            diag = np.exp(rng.uniform(-1, 1, 5))
        g = rng.normal(size=5); h = rng.normal(size=5)
        js = [j for j in J if feasible(diag, g, h, j, T)]
        hist[len(js)] = hist.get(len(js), 0) + 1
        if kind == 'E3' and (len(js) > 2 or (len(js) == 2 and js[1] - js[0] != 1)): bad += 1
    return hist, bad
for kind, T in (('E3', 1), ('E3', 4), ('5distinct', 4)):
    print(kind, 'T =', T, 'histogram of #feasible rows j in -6..6, violations:', run(kind, 300, T))
