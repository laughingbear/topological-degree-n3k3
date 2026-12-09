
# c6_real_vs_chain.py -- does the chain dominate REAL column sequences?  real hexagon A_0..A_5, real columns J, K
import sys, itertools, collections, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
M = np.load('/tmp/own_chain_M.npy').astype(int); reg = np.load('/tmp/own_chain_reg.npz'); states = reg['states']; O = reg['O']; E = reg['E']
code2idx = -np.ones(2 ** 15, int); code2idx[states] = np.arange(len(states))
S4 = list(itertools.combinations(range(6), 4)); rng = np.random.default_rng(77)
def state(A, X):          # index of (chirotope of (A0..A4, X), beta = chi(A0, A4, A5, X))
    Pt = np.concatenate([A[:, :5], X[:, None]], 1); code = np.zeros(len(A), int)
    for k, S in enumerate(S4): code |= (np.linalg.det(Pt[:, list(S)]) > 0).astype(int) << k
    beta = np.linalg.det(np.stack([A[:, 0], A[:, 4], A[:, 5], X], 1)) > 0
    assert (code2idx[code] >= 0).all(); return 2 * code2idx[code] + (~beta)
N = 300000; A = rng.standard_normal((N, 6, 4)); A[::3] = rng.standard_normal((N // 3, 6, 4)) * np.array([1, 1, 1, 0.05]); J, K = rng.standard_normal((2, N, 4))
sJ, sK = state(A, J), state(A, K)
rows = [sink(A[:, 0], A[:, i], A[:, i + 1], J, K) for i in range(1, 5)]; real = sum(rows); w = M[sJ, sK]
print('real columns:', N, '; transition missing from chain:', int((w < -5).sum()), '; real gain > chain weight:', int((real > w).sum()),
      '; distribution of (chain weight - real gain):', dict(sorted(collections.Counter((w - real).tolist()).items())))
c04 = np.linalg.det(np.stack([A[:, 0], A[:, 4], J, K], 1)) > 0; r4 = (c04 & (sJ % 2 == 0) & (sK % 2 == 1)).astype(int)
print('row 4: real sink value vs relaxed literal, joint counts:', dict(sorted(collections.Counter(zip(rows[3].tolist(), r4.tolist())).items())))
# potential inequalities on real steps: O(K) >= E(J) + 2w - 3 and E(K) >= O(J) + 2w - 3 with the REAL gain
print('potential violated on real steps:', int(((O[sK] < E[sJ] + 2 * real - 3) | (E[sK] < O[sJ] + 2 * real - 3)).sum()))
