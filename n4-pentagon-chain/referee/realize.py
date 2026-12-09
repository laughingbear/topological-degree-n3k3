# realize.py -- try to realise a SAT sign map (all 4-subsets of n+m points) by real vectors in R^4: minimise hinge loss on
# sign * det / (product of norms) >= margin with random restarts (scipy L-BFGS).  Success => real configuration with that
# chirotope, hence the same sinks/gain.  Failure proves nothing.
import numpy as np, itertools, json, sys, time
from scipy.optimize import minimize
from lk_tools import sink_sum_closed, sink_sum_window, lk_nonsink
fn, n, m = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
mode = sys.argv[4] if len(sys.argv) > 4 else 'cyc'
model = {tuple(map(int, k.split())): v for k, v in json.load(open(fn)).items()}
npts = n + m + (1 if mode == 'win' else 0)
subs = list(model.keys()); idx = np.array(subs); sg = np.array([model[S] for S in subs], float)
def loss_grad(x, margin):
    V = x.reshape(npts, 4); M = V[idx]                      # (T,4,4)
    d = np.linalg.det(M); nrm = np.prod(np.linalg.norm(M, axis=2), axis=1)
    s = sg * d / nrm; viol = margin - s; act = viol > 0
    L = (viol[act] ** 2).sum()
    # gradient of det wrt entries: det * inv(M)^T ; ignore the norm derivative (treated as fixed scale; renormalise in loop)
    G = np.zeros_like(V)
    if act.any():
        Minv = np.linalg.inv(M[act]); dd = (d[act][:, None, None] * np.transpose(Minv, (0, 2, 1)))     # (Ta,4,4) d det/dM
        coef = (-2 * viol[act] * sg[act] / nrm[act])[:, None, None]
        np.add.at(G, idx[act], coef * dd)
    return L, G.ravel()
rng = np.random.default_rng(int(sys.argv[5]) if len(sys.argv) > 5 else 0)
t0 = time.time(); best = None
for rest in range(int(sys.argv[6]) if len(sys.argv) > 6 else 200):
    x = rng.standard_normal(npts * 4)
    for margin in (0.02, 0.05, 0.1):
        r = minimize(loss_grad, x, args=(margin,), jac=True, method='L-BFGS-B', options={'maxiter': 400})
        x = r.x; V = x.reshape(npts, 4); V = V / np.linalg.norm(V, axis=1, keepdims=True); x = V.ravel()
    V = x.reshape(npts, 4); d = np.linalg.det(V[idx]); ok = int((np.sign(d) == sg).sum());
    if best is None or ok > best[0]: best = (ok, V.copy())
    if ok == len(sg):
        A = V[:n]; B = V[n:n + m] if mode == 'cyc' else V[n:n + m + 1]
        S = sink_sum_closed(A, B) if mode == 'cyc' else sink_sum_window(A, B)
        lk, cons = lk_nonsink(A, -B, rng, nseg=300) if mode == 'cyc' else (None, None)
        print(f'REALISED after {rest+1} restarts [{time.time()-t0:.0f}s]: all {len(sg)} signs match; min |det| = {np.abs(d).min():.2e}; '
              f'sink sum S(A,B) = {S}; crossing-count lk(A,-B) = {lk} (consistent {cons})')
        np.save(fn.replace('.json', '_real.npy'), V); sys.exit(0)
    if rest % 20 == 19: print(f'restart {rest+1}: best signs matched {best[0]}/{len(sg)} [{time.time()-t0:.0f}s]', flush=True)
print('NOT realised; best', best[0], '/', len(sg))
