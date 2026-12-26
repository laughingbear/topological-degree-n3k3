# S31: FLOAT test of the cases NOT covered by Lemma P: G = lam I_3 (+) B with B a 2x2 block that is
# (neg) diag(mu, nu) with mu < 0 < nu, (negneg) both negative, (jordan) mu I + N, (cplx) rho * rotation(theta).
# Same relaxed LP per row j as lpP.py (conditions at the b's dropped), |t|, |u| <= T. Counts feasible j in -6..6.
import numpy as np, sys
from numpy.linalg import matrix_power as mp, inv
from scipy.optimize import linprog
rng = np.random.default_rng(int(sys.argv[1]))
def feasible(G, g, h, j, T):
    Gi = inv(G); P = lambda n: mp(G, n) if n >= 0 else mp(Gi, -n)
    rows_eq = [g, P(-j) @ h]; A_ub = []
    for t in list(range(-T, 0)) + list(range(1, T + 1)):
        for v in (P(t) @ g, P(-j - t) @ h):
            A_ub.append(np.append(-v / np.abs(v).max(), 1.0))
    A_eq = [np.append(r / np.abs(r).max(), 0.0) for r in rows_eq]
    res = linprog(c=[0] * 5 + [-1], A_ub=A_ub, b_ub=[0] * len(A_ub), A_eq=A_eq, b_eq=[0, 0],
                  bounds=[(-1, 1)] * 5 + [(None, 1)], method='highs')
    return res.status == 0 and -res.fun > 1e-7
def block(kind):
    if kind == 'neg':  return np.diag([-np.exp(rng.uniform(-1, 1)), np.exp(rng.uniform(-1, 1))])
    if kind == 'negneg': return np.diag(-np.exp(rng.uniform(-1, 1, 2)))
    if kind == 'jordan': m = np.exp(rng.uniform(-1, 1)); return np.array([[m, 1.0], [0, m]])
    if kind == 'cplx':
        r = np.exp(rng.uniform(-1, 1)) if rng.random() < 0.5 else 1.0; th = rng.uniform(0.2, 3.0)
        return r * np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
T = int(sys.argv[2])
for kind in ('neg', 'negneg', 'jordan', 'cplx'):
    hist = {}; ex = None
    for _ in range(150):
        lam = 1.0 if kind == 'cplx' else np.exp(rng.uniform(-1, 1))
        G = np.zeros((5, 5)); G[:3, :3] = lam * np.eye(3); G[3:, 3:] = block(kind)
        g = rng.normal(size=5); h = rng.normal(size=5)
        js = [j for j in range(-6, 7) if feasible(G, g, h, j, T)]
        hist[len(js)] = hist.get(len(js), 0) + 1
        if len(js) >= 3 and ex is None: ex = (np.round(np.diag(G), 3).tolist(), js)
    print(kind, 'T =', T, sorted(hist.items()), 'first with >= 3 rows:', ex)
