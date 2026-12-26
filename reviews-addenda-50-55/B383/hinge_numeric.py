# Reader B383: numeric test of the hinge lemma (step 2 of wave2/s04).
# t_l = y_l*a_l.  Hypotheses: sum t = 0, sum d_l t_l >= 0, sum t_l/d_l >= 0, t != 0.
# Claim: third largest |t_l| >= kappa * largest |t_l|, kappa = theta/(7 Lam^2).
# (1) LP: exact (float) minimum of (third largest)/(largest) over the cone, per D.
# (2) random feasible t by rejection.
import numpy as np, itertools, sys
from scipy.optimize import linprog
rng = np.random.default_rng(383)

def params(d):
    dmin, dmax = d.min(), d.max()
    gaps = [abs(d[i]-d[j]) for i in range(5) for j in range(i+1,5)]
    theta = min(gaps)/dmin          # weakest reading: |d_l-d_l'| >= theta*d_min
    Lam = dmax/dmin
    return theta, Lam

def best_ratio(d):
    """min over the cone of (third largest |t|)/(largest |t|) by LPs.
    Normalise the largest to t_l = sgn (|t_l|=1), allow |t_l'|<=1 for a second index,
    bound the other three by s, minimise s."""
    best = np.inf
    for l in range(5):
        for lp in range(5):
            if lp == l: continue
            others = [j for j in range(5) if j not in (l, lp)]
            for sgn in (1.0, -1.0):
                # variables t_0..t_4, s
                c = np.zeros(6); c[5] = 1
                A_eq = [list(np.ones(5))+[0], [1 if j==l else 0 for j in range(5)]+[0]]
                b_eq = [0, sgn]
                A_ub = []; b_ub = []
                A_ub.append(list(-d)+[0]); b_ub.append(0)       # sum d t >= 0
                A_ub.append(list(-1/d)+[0]); b_ub.append(0)     # sum t/d >= 0
                for j in others:
                    r = [0]*6; r[j] = 1; r[5] = -1; A_ub.append(r); b_ub.append(0)
                    r = [0]*6; r[j] = -1; r[5] = -1; A_ub.append(r); b_ub.append(0)
                bounds = [(-1,1)]*5 + [(0,None)]
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
                if res.status == 0:
                    best = min(best, res.x[5])
    return best

worst = np.inf; rows = []
NT = int(sys.argv[1]) if len(sys.argv) > 1 else 400
for trial in range(NT):
    mode = trial % 4
    if mode == 0: d = np.sort(rng.uniform(1, 3, 5))
    elif mode == 1: d = np.sort(np.exp(rng.uniform(0, 4, 5)))
    elif mode == 2: d = np.sort(1 + np.cumsum(rng.uniform(0.01, 0.2, 5)))
    else:
        g = rng.uniform(1.05, 6); d = g**np.arange(5) * np.exp(rng.uniform(-0.02, 0.02, 5))
    theta, Lam = params(d)
    kap_rep = theta/(7*Lam**2)
    kap_mine = theta/(3*Lam*(Lam-1))
    br = best_ratio(d)
    rows.append((br/kap_rep, br/kap_mine, br, kap_rep, kap_mine, theta, Lam))
    assert br >= kap_mine*(1-1e-7), (d, br, kap_mine)
    assert br >= kap_rep*(1-1e-7), (d, br, kap_rep)
rows = np.array(rows)
print("LP test, %d random D: min of (true best ratio)/(theta/(7 Lam^2)) = %.4g ; min of (true best ratio)/(theta/(3 Lam (Lam-1))) = %.4g" % (NT, rows[:,0].min(), rows[:,1].min()))
print("no violation of the lemma in LP test")

# (2) rejection sampling
viol = 0; tested = 0; minratio = np.inf
for trial in range(2000):
    d = np.sort(np.exp(rng.uniform(0, 2, 5)))
    theta, Lam = params(d); kap = theta/(7*Lam**2)
    # basis of the subspace sum t = 0, random directions, concentrated near "two large terms"
    for rep in range(200):
        t = rng.normal(size=5) * 10.0**rng.integers(-6, 1, size=5)
        t -= t.mean()                      # sum t = 0 (destroys smallness a little; fine)
        # second kind: two opposite large terms plus tiny noise
        if rep % 2:
            l, lp = rng.choice(5, 2, replace=False)
            t = rng.normal(size=5) * 10.0**rng.uniform(-8, -1)
            t[l] = 1; t[lp] = 0; t[lp] = -t.sum()
        if t @ d >= 0 and (t/d).sum() >= 0:
            tested += 1
            a = np.sort(np.abs(t))[::-1]
            ratio = a[2]/a[0]
            minratio = min(minratio, ratio/kap)
            if ratio < kap: viol += 1
print("rejection test: feasible samples %d, violations %d, min (third/largest)/kappa = %.4g" % (tested, viol, minratio))
