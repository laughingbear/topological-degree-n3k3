# Referee B4, part 1: the rung-2 column chain of Addendum 21 rebuilt WITHOUT a SAT solver and without package code.
# Labels 0 < 1 < 2 < 3 < 4 < 5 < J < K.  State (tau, beta): tau = chirotope on {0,1,2,3,4,J} (15 signs, 3-term GP), beta = chi(0,4,5,J).
# Transition: chirotope E on {0,1,2,3,4,J,K} (35 signs, GP on all seven 6-subsets) restricting to tau; next state = E on {0..4,K}
# (K renamed J), beta'.  Weight = signed sinks of the cells (i,i+1,J,K), i = 1,2,3, read from E, plus the row-4 cell {4,5,J,K}:
# its sink needs chi(4,5,J,K) = g, chi(0,5,J,K) = -g (both column-local, free), chi(0,4,J,K) = g, chi(0,4,5,K) = -g (beta' = -g),
# chi(0,4,5,J) = g (beta = g); maximising over the two free signs gives +1 iff (chi(0,4,J,K), beta, beta') = (+,+,-), else 0.
# Method: brute force. 6-point chirotopes = the GP-consistent vectors among 2^15; for each tau, every tau' with the same five signs
# on {0..4} and every one of the 2^10 sign vectors on the sets {a,b,J,K} is tested against the 75 relations of the five 6-sets
# ({0..4} minus x) + {J,K}.
# Output: b4_chain.npz (edge list over the 7680 states) and the counts.   Run: python3 b4_chain.py   (~1-2 min)
import itertools, time, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import perm_sign
t0 = time.time(); J, K = 10, 11
P6 = (0, 1, 2, 3, 4, J); S6 = list(itertools.combinations(P6, 4)); i6 = {S: i for i, S in enumerate(S6)}

# ---- 6-point chirotopes ----
bits = (((np.arange(2 ** 15)[:, None] >> np.arange(15)) & 1) * 2 - 1).astype(np.int8)
ok = np.ones(2 ** 15, bool)
def c6(t): return bits[:, i6[tuple(sorted(t))]] * perm_sign(t)
for s in itertools.combinations(P6, 2):
    a, b, c, d = [x for x in P6 if x not in s]
    X = c6(s + (a, b)) * c6(s + (c, d)); Y = -c6(s + (a, c)) * c6(s + (b, d)); Z = c6(s + (a, d)) * c6(s + (b, c))
    ok &= ~((X == Y) & (Y == Z))
TAU = bits[ok]; NT = len(TAU); print(f"six-point chirotopes: {NT}", flush=True)
base_cols = [i6[S] for S in S6 if J not in S]                       # the five signs on {0..4}
jon_sets = [S for S in S6 if J in S]                                 # ten sets T + {J}
base_key = ((TAU[:, base_cols] > 0) * (1 << np.arange(5))).sum(1)
groups = {k: np.nonzero(base_key == k)[0] for k in range(32)}
print("tau per base-sign class:", sorted({len(g) for g in groups.values()}))

# ---- 7-point extensions ----
PAIRS = list(itertools.combinations(range(5), 2))                   # the ten sets {a,b,J,K}
ipair = {p: i for i, p in enumerate(PAIRS)}
JK = (((np.arange(1024)[:, None] >> np.arange(10)) & 1) * 2 - 1).astype(np.int8)     # (1024, 10)

def sym(t):
    """sign source of chi(t) for an ordered tuple t on {0..4,J,K}: returns (kind, index, permutation sign)."""
    S = tuple(sorted(t)); ps = perm_sign(t)
    if K in S and J in S: return ('JK', ipair[(S[0], S[1])], ps)
    if K in S: return ('K', i6[tuple(J if x == K else x for x in S)], ps)   # tau' stored with K renamed J (order-preserving)
    return ('T', i6[S], ps)                                                 # sets inside {0..4,J}

RELS = []
for x in range(5):
    Sx = tuple(y for y in range(5) if y != x) + (J, K)
    for s in itertools.combinations(Sx, 2):
        a, b, c, d = [y for y in Sx if y not in s]
        RELS.append([(sym(s + (a, b)), sym(s + (c, d))), (sym(s + (a, c)), sym(s + (b, d))), (sym(s + (a, d)), sym(s + (b, c)))])
print("relations through {J,K}:", len(RELS))
CELL = []
for i in (1, 2, 3):
    G = (i, i + 1, J, K); CELL.append((sym(G), [sym(G[:k] + (0,) + G[k + 1:]) for k in range(4)]))
c04 = ipair[(0, 4)]

def val(src, tau, taup):
    kind, idx, ps = src
    if kind == 'T': return int(tau[idx]) * ps                      # scalar
    if kind == 'K': return (taup[:, idx] * ps)[:, None]            # (n', 1)
    return (JK[:, idx] * ps)[None, :]                              # (1, 1024)

nE = 0; src_l = []; dst_l = []; b_l = []; a_l = []; NEG = -99
for s in range(NT):
    tau = TAU[s]; cand = groups[int(base_key[s])]; taup = TAU[cand]
    valid = np.ones((len(cand), 1024), bool)
    for rel in RELS:
        pr = [val(p, tau, taup) * val(q, tau, taup) for p, q in rel]
        X, Y, Z = pr[0], -pr[1], pr[2]
        valid &= ~((X == Y) & (Y == Z))
    w = np.zeros((len(cand), 1024), np.int8)
    for g_src, hs in CELL:
        g = val(g_src, tau, taup) * np.ones((1, 1), np.int8); allneg = np.ones((len(cand), 1024), bool)
        for h in hs: allneg &= (val(h, tau, taup) == -g)
        w += (allneg * g).astype(np.int8)
    nE += int(valid.sum())
    wm = np.where(valid, w, NEG); b = wm.max(1)                              # best weight of rows 1-3 over all extensions
    a = np.where(valid & (JK[:, c04] == 1)[None, :], w, NEG).max(1)          # ... over extensions with chi(0,4,J,K) = +
    has = b > NEG
    src_l.append(np.full(int(has.sum()), s)); dst_l.append(cand[has]); b_l.append(b[has]); a_l.append(a[has])
    if (s + 1) % 960 == 0: print(f"  tau {s+1}/{NT}: {nE} extensions  [{time.time()-t0:.0f}s]", flush=True)
S = np.concatenate(src_l); D = np.concatenate(dst_l); B = np.concatenate(b_l).astype(np.int64); A = np.concatenate(a_l).astype(np.int64)
print(f"seven-point chirotopes (extensions): {nE};  (tau, tau') pairs with an extension: {len(S)}")
# edges over states index = 2*tau + (beta == -1)
es, ed, ew = [], [], []
for be in (0, 1):
    for be2 in (0, 1):
        w = B.copy()
        if be == 0 and be2 == 1: w = np.maximum(B, A + 1)                     # (beta, beta') = (+, -) and chi(0,4,J,K) = +
        es.append(2 * S + be); ed.append(2 * D + be2); ew.append(w)
es, ed, ew = np.concatenate(es), np.concatenate(ed), np.concatenate(ew)
print(f"chain: {2*NT} states, {len(es)} state-to-state entries, weights {sorted(set(ew.tolist()))}  [{time.time()-t0:.0f}s]")
np.savez_compressed(os.path.join(os.path.dirname(os.path.abspath(__file__)), "b4_chain.npz"), TAU=TAU, src=es, dst=ed, w=ew)
