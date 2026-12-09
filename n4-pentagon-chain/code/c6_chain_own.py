
# c6_chain_own.py -- referee's own rebuild of the rung-2 column chain (numpy only, no SAT, no package code).
# Relaxation R as read from context/p247_chain.py + p295_registers.py:
#   state  = (GP sign map on the 4-subsets of {0,1,2,3,4,J}, bit beta_J)             [beta_J stands for chi(0,4,5,J)]
#   step   = GP sign map on the 4-subsets of {0,1,2,3,4,J,K}; weight = sinks of cells (i,i+1,J,K), i = 1,2,3, seen from 0 (signed)
#            + 1 if chi(0,4,J,K) = +, beta_J = +, beta_K = -   (row 4: only the three literals of a POSITIVE sink that avoid chi(4,5,J,K), chi(0,5,J,K))
# A 7-point sign map satisfies all 3-term GP relations iff its seven 6-point restrictions do (each relation lives on 6 points).
import itertools, time, numpy as np
t0 = time.time()
pts6 = range(6); S4 = list(itertools.combinations(pts6, 4)); ix6 = {s: i for i, s in enumerate(S4)}
def perm_sign(t):
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s
bits = ((np.arange(2 ** 15)[:, None] >> np.arange(15)) & 1) * 2 - 1
chi6 = lambda t: bits[:, ix6[tuple(sorted(t))]] * perm_sign(t)
valid = np.ones(2 ** 15, bool)
for lam in itertools.combinations(pts6, 2):
    p, q, s, t = [z for z in pts6 if z not in lam]
    t1 = chi6(lam + (p, q)) * chi6(lam + (s, t)); t2 = -chi6(lam + (p, s)) * chi6(lam + (q, t)); t3 = chi6(lam + (p, t)) * chi6(lam + (q, s))
    valid &= ~((t1 == t2) & (t2 == t3))
states = np.nonzero(valid)[0]; NS = len(states); print('six-point GP sign maps:', NS)
bit = lambda codes, pos: (codes >> pos) & 1
base_sets = [S for S in S4 if 5 not in S]; basecode = sum(bit(states, ix6[S]) << k for k, S in enumerate(base_sets))
J, K = 5, 6; pairs = list(itertools.combinations(range(5), 2)); jkix = {pr: k for k, pr in enumerate(pairs)}; jk = np.arange(1024)
def parts(i):
    """for the 6-subset Q = {0..4}\{i} + {J,K}: standard 15-bit code as a sum of a part from s (sets without K), from s' (K, no J), from the JK bits"""
    Q = [x for x in range(7) if x != i]; r = {x: k for k, x in enumerate(Q)}
    a = np.zeros(NS, np.int64); b = np.zeros(NS, np.int64); c = np.zeros(1024, np.int64)
    for S in itertools.combinations(Q, 4):
        pos = ix6[tuple(r[x] for x in S)]
        if K not in S: a |= bit(states, ix6[S]) << pos
        elif J not in S: b |= bit(states, ix6[tuple(5 if x == 6 else x for x in S)]) << pos
        else: c |= bit(jk, jkix[(S[0], S[1])]) << pos
    return a, b, c
PARTS = [parts(i) for i in range(5)]
sgn = lambda x: 2 * x - 1
# sink literals (derived by hand from the definition; see report): positive sink of row i <=> jk(i,i+1)=+, jk(0,i+1)=-, jk(0,i)=+, s'(0,i,i+1,K)=-, s(0,i,i+1,J)=+
jkpos = [(bit(jk, jkix[(i, i + 1)]) == 1) & (bit(jk, jkix[(0, i + 1)]) == 0) & (bit(jk, jkix[(0, i)]) == 1) for i in (1, 2, 3)]
jkneg = [(bit(jk, jkix[(i, i + 1)]) == 0) & (bit(jk, jkix[(0, i + 1)]) == 1) & (bit(jk, jkix[(0, i)]) == 0) for i in (1, 2, 3)]
sbit = [bit(states, ix6[(0, i, i + 1, 5)]) for i in (1, 2, 3)]            # chi(0,i,i+1,X) of the state on {0..4,X}
c04 = bit(jk, jkix[(0, 4)])
W = np.full((NS, NS, 2), -9, np.int8); n7 = 0
for g in range(32):
    G = np.nonzero(basecode == g)[0]
    if len(G) == 0: continue
    ok = np.ones((len(G), len(G), 1024), bool)
    for a, b, c in PARTS: ok &= valid[a[G][:, None, None] + b[G][None, :, None] + c[None, None, :]]
    n7 += int(ok.sum())
    w = np.zeros((len(G), len(G), 1024), np.int8)
    for r_ in range(3):
        sJ = sbit[r_][G][:, None, None]; sK = sbit[r_][G][None, :, None]
        w += (jkpos[r_][None, None, :] & (sJ == 1) & (sK == 0)).astype(np.int8); w -= (jkneg[r_][None, None, :] & (sJ == 0) & (sK == 1)).astype(np.int8)
    w = np.where(ok, w, -9)
    for cv in (0, 1): W[np.ix_(G, G, [cv])] = w[:, :, c04 == cv].max(-1)[:, :, None]
print('seven-point GP sign maps (extensions):', n7, '; state pairs with at least one extension:', int((W.max(-1) > -9).sum()), f'[{time.time()-t0:.0f}s]')
# chain on (state, beta): index 2*s + (beta == -1)
NEG = -10 ** 6; Wm = W.astype(np.int64); Wm[Wm == -9] = NEG
M = np.full((2 * NS, 2 * NS), NEG, np.int64)
plain = Wm.max(-1)
for bj in (0, 1):
    for bk in (0, 1):
        M[bj::2, bk::2] = np.maximum(Wm[:, :, 0], Wm[:, :, 1] + 1) if (bj == 0 and bk == 1) else plain
M[M < -1000] = NEG
print('chain entries:', int((M > NEG).sum()), '; weights:', dict(zip(*[x.tolist() for x in np.unique(M[M > NEG], return_counts=True)])))
np.save('/tmp/own_chain_M.npy', M.astype(np.int8).clip(-9, 9))
def mp(v, Mx):  # max-plus  out[t] = max_s v[s] + Mx[s,t]
    out = np.full(Mx.shape[1], NEG, np.int64)
    for lo in range(0, Mx.shape[0], 512): out = np.maximum(out, (v[lo:lo + 512, None] + Mx[lo:lo + 512]).max(0))
    return np.maximum(out, NEG)
f = np.zeros(2 * NS, np.int64); L = []
for k in range(1, 13): f = mp(f, M); L.append(int(f.max()))
print('free-start maximum gain of k columns, k = 1..12:', L); print('floor((3k+2)/2):                              ', [(3 * k + 2) // 2 for k in range(1, 13)])
M2 = np.where(M > NEG, 2 * M - 3, NEG); O = np.full(2 * NS, NEG, np.int64); E = np.zeros(2 * NS, np.int64); it = 0
while True:
    O2 = mp(E, M2); E2 = np.maximum(0, mp(O, M2)); it += 1
    if (O2 == O).all() and (E2 == E).all(): break
    O, E = O2, E2
    if it > 200 or O.max() > 50 or E.max() > 50: print('NOT CONVERGED'); break
print(f'registers (units 2w-3), fixed point after {it} sweeps: max O = {int(O.max())}, max E = {int(E.max())}; value counts O {dict(zip(*[x.tolist() for x in np.unique(O, return_counts=True)]))}, E {dict(zip(*[x.tolist() for x in np.unique(E, return_counts=True)]))}  [{time.time()-t0:.0f}s]')
np.savez('/tmp/own_chain_reg.npz', O=O, E=E, states=states)
