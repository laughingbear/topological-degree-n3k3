# p2c_real_steps.py -- P2(c): real pentagons and real column steps against the referee's own chain (pent_chain_own.npz).
# For each real step (A_0..A_4, J, K): state s = sign map on {A_0..A_4, J}, s' = sign map on {A_0..A_4, K} relabelled K -> J
# (order 0<1<2<3<4<K preserved), real gain from the definition (vectorised), checks: transition present in the chain,
# real gain <= chain weight W[s,s'], potential inequality phi(s') >= phi(s) + gain - 1.  Also random real WALKS of length k:
# the state after step t (from the pair (c_{t-1}, c_t)) equals the state before step t+1 (from (c_t, c_{t+1})), and the total
# gain of k consecutive real columns is <= k + 1.
import numpy as np, itertools, sys, time
t0 = time.time()
Z = np.load('/home/claude/ref/pent_chain_own.npz'); states = Z['states']; W = Z['W']; phi = np.load('/home/claude/ref/pent_phi_own.npy')
sidx = {int(c): i for i, c in enumerate(states)}
S4_6 = list(itertools.combinations(range(6), 4)); ix6 = {S: i for i, S in enumerate(S4_6)}
def perm_parity(t):
    inv = sum(1 for a in range(len(t)) for b in range(a + 1, len(t)) if t[a] > t[b]); return -1 if inv % 2 else 1
def signs(V, tuples):
    """V: (N, p, 4) batch; tuples: list of ordered 4-tuples of point indices -> (N, len(tuples)) array of det signs"""
    M = np.stack([V[:, list(t), :] for t in tuples], axis=1)          # (N, T, 4, 4)
    return np.sign(np.linalg.det(M)).astype(np.int64)
def state_code(V6):
    """V6: (N, 6, 4) with points 0..4 = pentagon, 5 = column -> 15-bit code (bit = 1 for chi(S) = +1, S sorted)"""
    sg = signs(V6, S4_6); code = np.zeros(len(V6), np.int64)
    for q, S in enumerate(S4_6): code |= ((sg[:, q] > 0).astype(np.int64)) << ix6[S]
    return code
def real_gain(V7):
    """V7: (N, 7, 4), points 5 = J, 6 = K; rows 1..3 sinks from the definition"""
    g = np.zeros(len(V7), np.int64)
    for i in (1, 2, 3):
        cell = (i, i + 1, 5, 6); tl = [cell] + [tuple(0 if a == q else cell[a] for a in range(4)) for q in range(4)]
        sg = signs(V7, tl); c = sg[:, 0]; ok = np.all(sg[:, 1:] == -c[:, None], axis=1)
        g += np.where(ok, c, 0)
    return g
rng = np.random.default_rng(1209)
def gen(N, kind):
    if kind == 'gauss': return rng.standard_normal((N, 7, 4))
    if kind == 'clustered':
        c = rng.standard_normal((N, 1, 4)); return c + 0.05 * rng.standard_normal((N, 7, 4))
    if kind == 'flat': X = rng.standard_normal((N, 7, 4)); X[:, :, 3] *= 1e-3; return X
    if kind == 'mixed': X = rng.standard_normal((N, 7, 4)); X[:, 5:, :] = X[:, :1, :] + 0.1 * rng.standard_normal((N, 2, 4)); return X   # columns near A_0
    if kind == 'colsnear': X = rng.standard_normal((N, 7, 4)); X[:, 6, :] = X[:, 5, :] + 0.02 * rng.standard_normal((N, 4)); return X  # K near J
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
tot = 0; missing = 0; gain_gt = 0; pot_viol = 0; ghist = {}; slack = {}
for kind in ('gauss', 'clustered', 'flat', 'mixed', 'colsnear'):
    V = gen(N // 5, kind)
    s = state_code(V[:, [0, 1, 2, 3, 4, 5], :]); t = state_code(V[:, [0, 1, 2, 3, 4, 6], :]); g = real_gain(V)
    si = np.array([sidx.get(int(c), -1) for c in s]); ti = np.array([sidx.get(int(c), -1) for c in t])
    bad_state = int((si < 0).sum() + (ti < 0).sum())            # a real sign map must be a GP sign map
    w = W[si, ti]; present = w > -9
    missing += int((~present).sum()) + bad_state; gain_gt += int((g[present] > w[present]).sum())
    pot_viol += int((phi[ti[present]] < phi[si[present]] + g[present] - 1).sum()); tot += len(V)
    for v, c in zip(*np.unique(g, return_counts=True)): ghist[int(v)] = ghist.get(int(v), 0) + int(c)
    for v, c in zip(*np.unique(w[present] - g[present], return_counts=True)): slack[int(v)] = slack.get(int(v), 0) + int(c)
    print(f'{kind}: {len(V)} steps, non-GP real states {bad_state}, transitions missing {int((~present).sum())}, gain > weight {int((g[present] > w[present]).sum())} [{time.time()-t0:.0f}s]', flush=True)
print(f'TOTAL {tot} real steps: missing transitions {missing}, real gain > chain weight {gain_gt}, potential violations {pot_viol}')
print('real gain histogram', dict(sorted(ghist.items())), '; (chain weight - real gain) histogram', dict(sorted(slack.items())))
# ---- real walks ----
viol_chain = 0; viol_bound = 0; maxtot = {}; nwalk = 0
for k in (2, 3, 5, 8, 13, 21):
    for rep in range(2000):
        A = rng.standard_normal((5, 4)); C = rng.standard_normal((k + 1, 4))
        if rep % 2: C = A[0] + 0.3 * rng.standard_normal((k + 1, 4))    # columns bunched near A_0 (more sinks)
        V = np.stack([np.vstack([A, C[t], C[t + 1]]) for t in range(k)])
        gs = real_gain(V); sJ = state_code(V[:, [0, 1, 2, 3, 4, 5], :]); sK = state_code(V[:, [0, 1, 2, 3, 4, 6], :])
        viol_chain += int((sK[:-1] != sJ[1:]).sum())      # state after step t must be state before step t+1
        total = int(gs.sum()); maxtot[k] = max(maxtot.get(k, -99), total); viol_bound += total > k + 1; nwalk += 1
print(f'real walks: {nwalk} walks, chaining mismatches {viol_chain}, totals above k+1: {viol_bound}; largest real totals by k:', maxtot, '(bound k+1)')
print(f'done [{time.time()-t0:.0f}s]')
