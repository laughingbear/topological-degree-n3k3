# Write-up referee's own check of the potential argument (Theorem 26.2(b)),
# on the chain matrix produced by the cold reviewer's independent rebuild
# (referee/p2_chain_rebuild.py, re-run today -> /home/claude/ref/pent_chain_own.npz).
# Own code: own least-potential iteration, own certificate check, own window DP.
import numpy as np

d = np.load('/home/claude/ref/pent_chain_own.npz')
W = d['W'].astype(np.int64)          # (3840, 3840), -9 = no transition
NS = W.shape[0]
mask = W > -9
print('states', NS, 'transitions', int(mask.sum()))
vals, cnts = np.unique(W[mask], return_counts=True)
print('weight histogram over pairs:', dict(zip(vals.tolist(), cnts.tolist())))

# --- my own least potential: phi = least f >= 0 with f(t) >= f(s) + W[s,t] - 1 ---
# iterate f_{n+1}(t) = max(0, max_s f_n(s) + W[s,t] - 1) from f = 0 (Knaster-Tarski from below)
B = -10**9
M = np.where(mask, W - 1, B)
phi = np.zeros(NS, np.int64)
for sweep in range(1, 1000):
    upd = np.maximum(0, (phi[:, None] + M).max(0))
    if (upd == phi).all():
        print('my potential: fixed point after', sweep, 'sweeps')
        break
    phi = upd
v, c = np.unique(phi, return_counts=True)
print('my phi values:', dict(zip(v.tolist(), c.tolist())), '; min', phi.min(), 'max', phi.max())

# --- certificate, checked literally on every transition ---
s_idx, t_idx = np.nonzero(mask)
lhs = phi[t_idx]; rhs = phi[s_idx] + W[s_idx, t_idx] - 1
print('phi >= 0 everywhere:', bool((phi >= 0).all()))
print('violations of phi(t) >= phi(s) + w - 1:', int((lhs < rhs).sum()), 'of', len(s_idx))

# --- the walk bound derived from the certificate, telescoping by hand ---
# sum w_i <= sum (phi(s_i) - phi(s_{i-1}) + 1) = k + phi(end) - phi(start) <= k + max - min
print('=> any k-step walk weighs <= k +', int(phi.max() - phi.min()))

# --- my own window DP, free start, k = 1..45 (goes past the shipped 40) ---
f = np.zeros(NS, np.int64); bad = []
MW = np.where(mask, W, B)
for k in range(1, 46):
    f = (f[:, None] + MW).max(0)
    if f.max() != k + 1: bad.append((k, int(f.max())))
print('window maxima == k+1 for k = 1..45:', 'YES' if not bad else f'NO {bad}')

# --- adjacent-row fact (Thm 26.4, n = 4 remark) on random real vectors ---
rng = np.random.default_rng(20261209)
def chi(*v): return np.sign(np.linalg.det(np.stack(v)))
def sink_sign(A0, Ai, Aj, J, K):
    cell = [Ai, Aj, J, K]; g = chi(*cell)
    for a in range(4):
        rep = list(cell); rep[a] = A0
        if chi(*rep) != -g: return 0
    return int(g)
same = 0; trials = 20000
for _ in range(trials):
    V = rng.normal(size=(6, 4))        # A0, A1, A2, A3, J, K  (quadrilateral base)
    s1 = sink_sign(V[0], V[1], V[2], V[4], V[5])
    s2 = sink_sign(V[0], V[2], V[3], V[4], V[5])
    if s1 != 0 and s1 == s2: same += 1
print('adjacent rows sinks of the same sign (should be 0):', same, 'of', trials)

# --- row-block arithmetic of section 5(d) ---
# blocks of 3 consecutive rows -> pentagon, rate 1; 2 -> quadrilateral, rate 1; 1 -> triangle, rate 1/2
from functools import lru_cache
@lru_cache(None)
def best_rate(r):
    if r == 0: return 0.0
    out = 1e9
    for b, rate in ((3, 1.0), (2, 1.0), (1, 0.5)):
        if r >= b: out = min(out, rate + best_rate(r - b))
    return out
ok = [n for n in range(3, 15) if best_rate(n - 2) <= n / 4 + 1e-9]
print('n with block rate <= n/4:', ok, '(claimed exactly 3, 4, 5, 6, 8)')
for n in (3, 4, 5, 6, 8, 10): print(f'  n={n}: rate {best_rate(n-2)} vs n/4 = {n/4}')
