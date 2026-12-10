#!/usr/bin/env python3
"""Referee's own rebuild of the pentagon chain (independent of c6_chain_own.py) and the B2 checks.
States: GP sign maps on the 4-subsets of {0,1,2,3,4,J} (J=5).  Transition (s,s'): weight = max over GP sign maps on
{0..4,J,K} restricting to s on {0..4,J} and s' on {0..4,K} of the signed sink count of rows 1..3 (cells (i,i+1,J,K) seen from 0).
Outputs: weight histogram, L_5(k) k=1..12, closed-walk maxima, least potential phi, greatest {0,1} potential psi, B2 (a)-(d).
"""
import itertools, numpy as np, time, sys
t0 = time.time()
P6 = list(range(6)); S4_6 = list(itertools.combinations(P6, 4)); ix6 = {S: k for k, S in enumerate(S4_6)}
def par(t): return sum(1 for a in range(len(t)) for b in range(a + 1, len(t)) if t[a] > t[b]) % 2
def chi_of(table, ix, t):
    """table: array (..., nsets) of +-1; t ordered tuple"""
    v = table[..., ix[tuple(sorted(t))]]; return -v if par(t) else v
def gp_ok(table, ix, pts, must=()):
    ok = np.ones(table.shape[:-1], bool)
    for six in itertools.combinations(pts, 6):
        if any(m not in six for m in must): continue
        for lam in itertools.combinations(six, 2):
            a, b, c, d = [x for x in six if x not in lam]
            t1 = chi_of(table, ix, lam + (a, b)) * chi_of(table, ix, lam + (c, d))
            t2 = -chi_of(table, ix, lam + (a, c)) * chi_of(table, ix, lam + (b, d))
            t3 = chi_of(table, ix, lam + (a, d)) * chi_of(table, ix, lam + (b, c))
            ok &= ~((t1 == t2) & (t2 == t3))
    return ok
# --- six-point states
T6 = ((np.arange(1 << 15)[:, None] >> np.arange(15)) & 1) * 2 - 1
states = np.nonzero(gp_ok(T6, ix6, P6))[0]; X = T6[states]; NS = len(states); print('6-point GP sign maps:', NS)
names = [''.join('J' if x == 5 else str(x) for x in S) for S in S4_6]
# --- seven-point maps: points 0..4, J=5, K=6.  Sets: base (no J,K): 5; J-only: 10; K-only: 10; JK: 10.
P7 = list(range(7)); S4_7 = list(itertools.combinations(P7, 4)); ix7 = {S: k for k, S in enumerate(S4_7)}
base = [S for S in S4_7 if 5 not in S and 6 not in S]; Jonly = [S for S in S4_7 if 5 in S and 6 not in S]
Konly = [S for S in S4_7 if 6 in S and 5 not in S]; JK = [S for S in S4_7 if 5 in S and 6 in S]
basecode = sum(((X[:, ix6[S]] + 1) // 2) << k for k, S in enumerate(base))
# sink conditions in terms of 7-point sets (ordered tuples): row i cell (i,i+1,J,K)
def sink_terms(i):
    cell = (i, i + 1, 5, 6); return [cell] + [cell[:a] + (0,) + cell[a + 1:] for a in range(4)]
W = np.full((NS, NS), -9, np.int8); n7 = 0
for g in range(32):
    G = np.nonzero(basecode == g)[0]; nG = len(G)
    if nG == 0: continue
    # build the 7-point table for all (sJ in G, sK in G, jkbits in 0..1023): shape (nG, nG, 1024, 35)
    T = np.empty((nG, nG, 1024, 35), np.int8)
    jk = ((np.arange(1024)[:, None] >> np.arange(10)) & 1) * 2 - 1
    for S in S4_7:
        k = ix7[S]
        if 5 not in S and 6 not in S: T[:, :, :, k] = X[G][:, None, None, ix6[S]]
        elif 6 not in S: T[:, :, :, k] = X[G][:, None, None, ix6[S]]
        elif 5 not in S: T[:, :, :, k] = X[G][None, :, None, ix6[tuple(5 if x == 6 else x for x in S)]]
        else: T[:, :, :, k] = jk[None, None, :, JK.index(S)]
    ok = gp_ok(T, ix7, P7, must=(5, 6)); n7 += int(ok.sum())
    w = np.zeros((nG, nG, 1024), np.int8)
    for i in (1, 2, 3):
        terms = sink_terms(i); c = chi_of(T, ix7, terms[0]); reps = [chi_of(T, ix7, t) for t in terms[1:]]
        pos = (c == 1); neg = (c == -1)
        for r in reps: pos &= (r == -1); neg &= (r == 1)
        w += pos.astype(np.int8); w -= neg.astype(np.int8)
    w = np.where(ok, w, -9); W[np.ix_(G, G)] = w.max(-1)
print('7-point GP sign maps:', n7, '; transitions:', int((W > -9).sum()), '; weights:', dict(zip(*[x.tolist() for x in np.unique(W[W > -9], return_counts=True)])), f'[{time.time()-t0:.0f}s]')
NEG = -10 ** 6; Wm = W.astype(np.int64); Wm[Wm == -9] = NEG
def mp(v, M):
    out = np.full(M.shape[1], NEG, np.int64)
    for lo in range(0, M.shape[0], 256): out = np.maximum(out, (v[lo:lo + 256, None] + M[lo:lo + 256]).max(0))
    return np.maximum(out, NEG)
f = np.zeros(NS, np.int64); L = []
for k in range(1, 13): f = mp(f, Wm); L.append(int(f.max()))
print('L_5(k), k=1..12 (free start):', L)
# (a) least potential for (w - 1) by forward iteration from 0; greatest {0,1} potential = 1 - future excess
P1 = np.where(Wm > NEG, Wm - 1, NEG); phi = np.zeros(NS, np.int64); it = 0
while True:
    p2 = np.maximum(phi, mp(phi, P1)); it += 1
    if (p2 == phi).all(): break
    phi = p2
fut = np.zeros(NS, np.int64); P1T = np.ascontiguousarray(P1.T)
while True:
    f2 = np.maximum(fut, mp(fut, P1T))
    if (f2 == fut).all(): break
    fut = f2
psi = 1 - fut
def valid(fv):
    bad = 0
    for lo in range(0, NS, 256): bad += int(((fv[lo:lo + 256, None] + P1[lo:lo + 256] > fv[None, :]) & (P1[lo:lo + 256] > NEG)).sum())
    return bad
print(f'(a) least potential phi: ones = {int(phi.sum())}, values {sorted(set(phi.tolist()))}, violations {valid(phi)}, sweeps {it}')
print(f'    greatest potential psi: zeros = {int((psi == 0).sum())}, values {sorted(set(psi.tolist()))}, violations {valid(psi)}; disjoint (phi=1 & psi=0): {int(((phi==1)&(psi==0)).sum())}')
s2, t2 = np.nonzero(W == 2); s1, t1 = np.nonzero(W == 1)
tg = np.zeros(NS, bool); tg[t2] = True; print(f'    weight-2 transitions: {len(s2)}, distinct targets: {int(tg.sum())}, distinct sources: {len(set(s2.tolist()))}')
cl = tg.copy()
while True:
    c2 = cl.copy(); c2[t1[cl[s1]]] = True
    if (c2 == cl).all(): break
    cl = c2
print(f'    closure of weight-2 targets under weight-1 edges: {int(cl.sum())} states; equals phi==1: {bool((cl == (phi == 1)).all())}')
# (b),(c) determining sign sets.  B = 0/1 table
B = (X + 1) // 2
def is_function_of(fv, cols):
    key = B[:, cols] @ (1 << np.arange(len(cols))); o = np.argsort(key, kind='stable'); k = key[o]; p = fv[o]
    brk = np.r_[True, k[1:] != k[:-1]]; grp = np.cumsum(brk) - 1
    mn = np.full(grp[-1] + 1, 99); mx = np.full(grp[-1] + 1, -99); np.minimum.at(mn, grp, p); np.maximum.at(mx, grp, p)
    return bool((mn == mx).all())
for nm, fv in (('phi', phi), ('psi', psi)):
    hit = None
    for r in range(1, 8):
        for cols in itertools.combinations(range(15), r):
            if is_function_of(fv, list(cols)): hit = (r, [names[c] for c in cols]); break
        if hit: break
    print(f'(b) {nm} a function of <= 7 signs? {hit if hit else "NO"}', f'[{time.time()-t0:.0f}s]')
def exists_valid_on(cols):
    """is there a valid {0,1} potential that factors through the signs in cols?  least-fixed-point test"""
    key = B[:, cols] @ (1 << np.arange(len(cols))); n = 1 << len(cols)
    f = np.zeros(n, bool); f[key[t2]] = True
    if f[key[s2]].any(): return None
    e = np.unique(key[s1] * n + key[t1]); es, et = e // n, e % n
    while True:
        g = f.copy(); g[et[f[es]]] = True
        if (g == f).all(): break
        f = g
    return None if f[key[s2]].any() else f
res = {}
for r in range(1, 11):
    hits = [(cols, f) for cols in itertools.combinations(range(15), r) if (f := exists_valid_on(list(cols))) is not None]
    res[r] = hits; print(f'(c) sign sets of size {r} carrying a valid potential: {len(hits)}', f'[{time.time()-t0:.0f}s]', flush=True)
    if hits:
        for cols, f in hits: print('     ', [names[c] for c in cols], 'potential ones:', int(f.sum()), 'of', len(f))
        common = set(range(15))
        for cols, f in hits: common &= set(cols)
        print('      common to all:', [names[c] for c in sorted(common)]); break
# (d) tetrahedron indicators tau_T(J) = [-J in cone(T)]  <=> all five circuit coefficients of (T, J) have the same sign
taus = []
for Tset in itertools.combinations(range(5), 4):
    pts = list(Tset) + [5]
    coef = np.array([((-1) ** m) * chi_of(X, ix6, tuple(y for y in pts if y != x)) for m, x in enumerate(pts)])
    tau = (coef == coef[0]).all(0); taus.append(tau); print(f'(d) tau_{Tset}: true on {int(tau.sum())} states')
TT = np.array(taus).T.astype(np.int64); key = TT @ (1 << np.arange(5))
fn = all(len(set(phi[key == v].tolist())) <= 1 for v in np.unique(key))
basec = [k for k, S in enumerate(S4_6) if 5 not in S]; key2 = key * 32 + B[:, basec] @ (1 << np.arange(5))
fn2 = all(len(set(phi[key2 == v].tolist())) <= 1 for v in np.unique(key2))
print(f'(d) phi a function of the 5 taus: {fn}; of taus + 5 base signs: {fn2}')
# does ANY valid potential factor through taus (+ base signs)?  same least-fixed-point test on those keys
def exists_valid_key(key):
    n = int(key.max()) + 1; f = np.zeros(n, bool); f[key[t2]] = True
    if f[key[s2]].any(): return False
    e = np.unique(key[s1] * n + key[t1]); es, et = e // n, e % n
    while True:
        g = f.copy(); g[et[f[es]]] = True
        if (g == f).all(): break
        f = g
    return not f[key[s2]].any()
print(f'(d+) any valid potential a function of the 5 taus: {exists_valid_key(key)}; of taus + base signs: {exists_valid_key(key2)}')
np.save('/home/claude/review/own_W.npy', W); np.save('/home/claude/review/own_phi.npy', phi); np.save('/home/claude/review/own_X.npy', X)
print(f'done [{time.time()-t0:.0f}s]')
