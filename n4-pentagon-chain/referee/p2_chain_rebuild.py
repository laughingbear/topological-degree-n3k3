# p2_chain_rebuild.py -- referee's independent rebuild of the pentagon chain (P2), written from CLAIMS.md only.
# Points 0,1,2,3,4 = pentagon, 5 = J, 6 = K.  A sign map on the 4-subsets of a point set is stored as an integer whose bit
# at position ix[S] is 1 for chi(S) = +1 (S sorted).  chi of an ORDERED tuple = bit of the sorted set times the permutation sign.
# Nothing here is taken from code/; the sink is evaluated by applying the definition literally to each 7-point sign map.
import numpy as np, itertools, time, sys
t0 = time.time()

def perm_parity(t):
    inv = sum(1 for a in range(len(t)) for b in range(a + 1, len(t)) if t[a] > t[b]); return -1 if inv % 2 else 1

def make_index(points):
    return {S: i for i, S in enumerate(itertools.combinations(points, 4))}

def chi_codes(codes, ix, t):
    """chi(t) for an ordered 4-tuple t, evaluated on an array of integer codes (vectorised)."""
    S = tuple(sorted(t)); b = (codes >> ix[S]) & 1
    return (2 * b - 1) * perm_parity(t)

def gp_relations(points):
    """all 3-term GP relations on a point set: for pair {s,t} and a<b<c<d of the rest, the three terms."""
    rel = []
    for st in itertools.combinations(points, 2):
        rest = [x for x in points if x not in st]
        for (a, b, c, d) in itertools.combinations(rest, 4):
            rel.append((st, (a, b, c, d)))
    return rel

def valid_mask(points, codes, ix):
    ok = np.ones(len(codes), bool)
    for (s, t), (a, b, c, d) in gp_relations(points):
        T1 = chi_codes(codes, ix, (s, t, a, b)) * chi_codes(codes, ix, (s, t, c, d))
        T2 = -chi_codes(codes, ix, (s, t, a, c)) * chi_codes(codes, ix, (s, t, b, d))
        T3 = chi_codes(codes, ix, (s, t, a, d)) * chi_codes(codes, ix, (s, t, b, c))
        ok &= ~((T1 == T2) & (T2 == T3))
    return ok

# ---- states: GP sign maps on the 4-subsets of {0,1,2,3,4,J} ----
P6 = (0, 1, 2, 3, 4, 5); ix6 = make_index(P6)
all6 = np.arange(1 << 15, dtype=np.int64)
states = all6[valid_mask(P6, all6, ix6)]; NS = len(states)
print('states (6-point GP sign maps):', NS, f'[{time.time()-t0:.1f}s]')
state_index = {int(c): i for i, c in enumerate(states)}

# ---- 7-point maps ----
P7 = (0, 1, 2, 3, 4, 5, 6); ix7 = make_index(P7)
def embed(code6_bits_sets, codes, src_ix, dst_ix, relabel):
    """move bits of 4-subsets from a smaller index to the 7-point index under the point relabelling map"""
    out = np.zeros(len(codes), np.int64)
    for S, pos in src_ix.items():
        T = tuple(sorted(relabel[x] for x in S))
        out |= ((codes >> pos) & 1) << dst_ix[T]
    return out
idJ = {x: x for x in P6}                      # state s lives on {0..4, J=5}
idK = {0: 0, 1: 1, 2: 2, 3: 3, 4: 4, 5: 6}    # state s' lives on {0..4, K=6}: its point 5 (J) is K
emb_s = embed(None, states, ix6, ix7, idJ)    # 7-point partial code from s   (sets without K)
emb_t = embed(None, states, ix6, ix7, idK)    # 7-point partial code from s'  (sets without J)
# JK bits: the 10 sets {a,b,J,K}, a<b in 0..4, as a 10-bit number
jk_sets = [(a, b, 5, 6) for a, b in itertools.combinations(range(5), 2)]
jk = np.arange(1024, dtype=np.int64); emb_jk = np.zeros(1024, np.int64)
for q, S in enumerate(jk_sets): emb_jk |= ((jk >> q) & 1) << ix7[S]
# base code = bits of the 5 subsets of {0..4} (shared by s and s')
base_sets = list(itertools.combinations(range(5), 4))
base = np.zeros(NS, np.int64)
for q, S in enumerate(base_sets): base |= ((states >> ix6[S]) & 1) << q
print('base codes present:', len(set(base.tolist())), 'group sizes:', sorted(set(np.bincount(base).tolist()) - {0}))

# the 6-subsets of the 7 points other than {0..4,J} and {0..4,K}
six_sets = [tuple(x for x in P7 if x != i) for i in range(5)]
valid6 = valid_mask(P6, all6, ix6)            # table for the standard 6-point index
def restrict_to(codes7, six):
    """restriction of 7-point codes to a 6-subset `six`, re-indexed to the standard 6-point index (order preserved)"""
    r = {x: k for k, x in enumerate(six)}; out = np.zeros(len(codes7), np.int64)
    for S in itertools.combinations(six, 4):
        out |= ((codes7 >> ix7[S]) & 1) << ix6[tuple(r[x] for x in S)]
    return out

# sink weight applied to the DEFINITION on 7-point codes: rows i = 1,2,3; cell (i, i+1, J, K); A_0 = point 0
def weight_from_definition(codes7):
    w = np.zeros(len(codes7), np.int8)
    for i in (1, 2, 3):
        cell = (i, i + 1, 5, 6); g = chi_codes(codes7, ix7, cell); is_sink = np.ones(len(codes7), bool)
        for a in range(4):
            rep = list(cell); rep[a] = 0; is_sink &= (chi_codes(codes7, ix7, tuple(rep)) == -g)
        w += np.where(is_sink, g, 0).astype(np.int8)
    return w

NEG = -9
W = np.full((NS, NS), NEG, np.int8); n_ext = 0; whist = {}
for g in sorted(set(base.tolist())):
    G = np.nonzero(base == g)[0]; m = len(G)
    c7 = (emb_s[G][:, None, None] | emb_t[G][None, :, None] | emb_jk[None, None, :]).reshape(-1)   # all candidate 7-point codes
    ok = np.ones(len(c7), bool)
    for six in six_sets: ok &= valid6[restrict_to(c7, six)]
    # sanity: restrictions to {0..4,J} and {0..4,K} are s and s' by construction -> valid
    n_ext += int(ok.sum())
    w = weight_from_definition(c7); w = np.where(ok, w, NEG).reshape(m, m, 1024)
    for v, c in zip(*np.unique(w[w > NEG], return_counts=True)): whist[int(v)] = whist.get(int(v), 0) + int(c)
    W[np.ix_(G, G)] = w.max(-1)
print('extensions (7-point GP sign maps):', n_ext, f'[{time.time()-t0:.0f}s]')
print('state pairs with >= 1 extension:', int((W > NEG).sum()))
print('weight histogram over EXTENSIONS:', dict(sorted(whist.items())))
Wv = W[W > NEG]; print('weight histogram over STATE PAIRS (max over extensions):', dict(zip(*[x.tolist() for x in np.unique(Wv, return_counts=True)])))
np.savez('/home/claude/ref/pent_chain_own.npz', states=states, W=W)

# ---- L_5(k) by max-plus powers, free start ----
BIG = -10**6; M = W.astype(np.int64); M[W == NEG] = BIG
def maxplus(v, M):
    out = np.full(M.shape[1], BIG, np.int64)
    for lo in range(0, M.shape[0], 256): out = np.maximum(out, (v[lo:lo + 256, None] + M[lo:lo + 256]).max(0))
    return out
f = np.zeros(NS, np.int64); L = []
for k in range(1, 41): f = maxplus(f, M); L.append(int(f.max()))
print('L_5(k), k=1..40:', L); print('L_5(k) - (k+1):', sorted(set(L[k - 1] - (k + 1) for k in range(1, 41))))

# ---- least potential phi >= 0 with phi(s') >= phi(s) + w - 1 ----
M1 = np.where(M > BIG, M - 1, BIG); phi = np.zeros(NS, np.int64); it = 0
while True:
    nxt = np.maximum(phi, maxplus(phi, M1)); it += 1
    if (nxt == phi).all(): break
    phi = nxt
    if it > 500 or phi.max() > 100: print('potential RUNAWAY'); sys.exit(1)
print(f'least potential: fixed point after {it} sweeps; values/counts', dict(zip(*[x.tolist() for x in np.unique(phi, return_counts=True)])))
viol = 0
for lo in range(0, NS, 256):
    blk = M1[lo:lo + 256]; viol += int(((phi[lo:lo + 256, None] + blk > phi[None, :]) & (blk > BIG)).sum())
print('certificate: transitions violating phi(s\') >= phi(s) + w - 1:', viol, '; max phi =', int(phi.max()), '=> sum w <= k + max phi - min phi =', f'k + {int(phi.max()-phi.min())}')
np.save('/home/claude/ref/pent_phi_own.npy', phi)
print(f'done [{time.time()-t0:.0f}s]')
