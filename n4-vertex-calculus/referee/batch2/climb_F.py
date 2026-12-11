"""Attack Conjectures R and P (F1/F2) and the per-edge count (B3).  Own hill-climbs with Monte-Carlo cone measures.
usage: python3 -I climb_F.py MODE V seed steps [start]   MODE in X, pair, tworows, X2 (sum of two largest row excesses over disjoint rows)
start: 'random' (default), 'thmc' (perturbed Theorem C), or a path to a .npy map.  Final values re-measured with 200k samples.
Outputs one line + saves out/F_MODE_V_seed.npy"""
import sys, time, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import thmC, unit, degree; from mc import MC
mode, V, seed, steps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); start = sys.argv[5] if len(sys.argv) > 5 else 'random'
rng = np.random.default_rng(seed); mc = MC(V, 20000, seed=seed + 1000); h = mc.h
def objective(C):
    if mode == 'X':
        X, R, s = mc.X(C); return X + 1e-3 * R.sum(), (X,)
    if mode == 'pair':
        b, arg, R, s = mc.pairsum(C); return b + 1e-3 * R.sum(), (b, arg)
    if mode == 'tworows':
        b, arg, R, s = mc.tworows(C); return b + 1e-3 * R.sum(), (b, arg)
    if mode == 'X2':   # two largest row excesses over disjoint rows
        R, s, mu = mc.rowplus(C); ex = np.maximum(0, R - h / 2); best = -1
        for i in range(V):
            for j in range(i + 2, V):
                if i == 0 and j == V - 1: continue
                best = max(best, ex[i] + ex[j] + 0.5 * min(ex[i], ex[j]))
        return best + 1e-3 * R.sum(), (best,)
if start == 'random': C = unit(rng.standard_normal((V, 4)))
elif start == 'thmc': C = unit(thmC(V) + 0.3 * rng.standard_normal((V, 4)))
else: C = unit(np.load(start))
cur, info = objective(C); sig = 0.4; t0 = time.time(); best = (cur, C.copy())
for it in range(steps):
    k = rng.integers(1, 4); C2 = C.copy(); vs = rng.choice(V, k, replace=False)
    C2[vs] += sig * rng.standard_normal((k, 4)); C2 = unit(C2)
    try: v, inf2 = objective(C2)
    except np.linalg.LinAlgError: continue
    if v >= cur: C, cur, info = C2, v, inf2
    if cur > best[0]: best = (cur, C.copy())
    if it % 100 == 99: sig = max(sig * 0.9, 0.03)
C = best[1]
# re-measure with 200k samples
mcf = MC(V, 200000, seed=99)
R, s, mu = mcf.rowplus(C); X = np.maximum(0, R - h / 2).sum(); ps, parg, _, _ = mcf.pairsum(C); tr, targ, _, _ = mcf.tworows(C)
q = int((s < 0).sum()); d = degree(C)
print(f"{mode} V={V} seed={seed} start={start} steps={steps}: X={X:.3f} (h/2={h/2}, h={h}); rows>h/2: {np.round(np.sort(R[R > h/2])[::-1], 2).tolist()}; "
      f"max disjoint pair sum={ps:.3f} at {parg} (h+2={h+2}); max disjoint min(R,R')={tr:.3f} at {targ}; sumR={R.sum():.2f} (Vh/2={V*h/2}); deg={d} q={q}; {time.time()-t0:.0f}s", flush=True)
np.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), "out", f"F_{mode}_V{V}_s{seed}.npy"), C)
