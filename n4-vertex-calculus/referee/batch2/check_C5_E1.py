"""C5 (first part): sup over same-sign 5-configurations of mu(a,b,c,d)+mu(a,b,d,e) ~ 1.  E1: pairs with excess 0.1-0.2 and
sigma_min ~ 1 (far from any hyperplane); mechanism check (one cone near a half-space).  C3: exact excess formula check.
Own code. usage: python3 -I check_C5_E1.py"""
import sys, numpy as np, time
rng = np.random.default_rng(2024); U = rng.standard_normal((100000, 4))
def mu(M): return ((U @ np.linalg.inv(M.T).T) > 0).all(1).mean()
def pairval(P):
    a, b, c, d, e = P
    if np.linalg.det(np.array([a, b, c, d])) * np.linalg.det(np.array([a, b, d, e])) <= 0: return None
    return mu(np.array([a, b, c, d])), mu(np.array([a, b, d, e]))
def climb(obj, P, steps, sig=0.5):
    cur = obj(P)
    for it in range(steps):
        P2 = P + sig * rng.standard_normal(P.shape) * (rng.random((5, 1)) < 0.5); P2 /= np.linalg.norm(P2, axis=1)[:, None]
        v = obj(P2)
        if v >= cur: P, cur = P2, v
        if it % 100 == 99: sig *= 0.75
    return P, cur
print("=== C5: sup of mu(t)+mu(t') over same-sign pairs (5 restarts x 600 steps, 100k samples) ===")
best = 0
for r in range(5):
    P = rng.standard_normal((5, 4)); P /= np.linalg.norm(P, axis=1)[:, None]
    P, v = climb(lambda Q: (lambda pv: -1 if pv is None else pv[0] + pv[1])(pairval(Q)), P, 600)
    pv = pairval(P); a, b, c, d, e = P
    print(f"  restart {r}: mu+mu' = {v:.4f} (mu={pv[0]:.3f}, mu'={pv[1]:.3f}); |a.b|={abs(a@b):.2f} |c.d|={abs(c@d):.2f} |d.e|={abs(d@e):.2f} c.e={c@e:.2f}")
    best = max(best, v)
print(f"  SUP estimate {best:.4f}")
print("\n=== C3: exact excess formula ex = max(0, 1/2 - mu(bcde) - mu(acde) - mu(abce)) on unanimous 5-sets ===")
worst = 0; n = 0
while n < 40:
    P = rng.standard_normal((5, 4)); P /= np.linalg.norm(P, axis=1)[:, None]; a, b, c, d, e = P
    dep = np.array([(-1) ** m * np.linalg.det(np.delete(P, m, axis=0)) for m in range(5)])
    if not ((dep > 0).all() or (dep < 0).all()): continue
    n += 1; pv = pairval(P)
    if pv is None: print("  unanimous but signs differ?!"); continue
    lhs = max(0, pv[0] + pv[1] - 0.5); rhs = max(0, 0.5 - mu(P[[1,2,3,4]]) - mu(P[[0,2,3,4]]) - mu(P[[0,1,2,4]]))
    tot = sum(mu(np.delete(P, m, axis=0)) for m in range(5)); worst = max(worst, abs(lhs - rhs))
    if n <= 3: print(f"  5-set {n}: ex (direct) {lhs:.4f}, formula {rhs:.4f}, sum of the 5 cone measures {tot:.4f} (should be 1)")
print(f"  max |direct - formula| over 40 unanimous 5-sets: {worst:.4f} (MC noise ~0.005)")
print("\n=== E1: for delta in 0.05,0.1,0.2,0.3: maximise sigma_min(5x4) subject to excess >= delta ===")
def excess(P):
    pv = pairval(P); return -1 if pv is None else max(0.0, pv[0] + pv[1] - 0.5)
def smin(P): return np.linalg.svd(P, compute_uv=False)[-1]
for delta in (0.05, 0.1, 0.2, 0.3):
    bestf = -1; bestP = None
    for r in range(3):
        P = rng.standard_normal((5, 4)); P /= np.linalg.norm(P, axis=1)[:, None]
        P, v = climb(lambda Q: min(excess(Q), delta + 0.02) + 0.01 * smin(Q), P, 400)
        if excess(P) < delta: continue
        P, v = climb(lambda Q: smin(Q) if excess(Q) >= delta else -1, P, 500, sig=0.3)
        if v > bestf: bestf, bestP = v, P
    if bestP is None: print(f"  delta={delta}: no configuration reached"); continue
    pv = pairval(bestP); a, b, c, d, e = bestP
    # mechanism: the 5 cones of the 5-set partition S^3; which cone is near a half-space?
    cones = [mu(np.delete(bestP, m, axis=0)) for m in range(5)]
    print(f"  delta={delta}: max sigma_min = {bestf:.3f} (regular simplex: {np.sqrt(5/4):.3f}); excess {excess(bestP):.3f}; mu,mu' = {pv[0]:.3f},{pv[1]:.3f}; "
          f"the five cones S\\x: {np.round(cones, 3).tolist()}")
