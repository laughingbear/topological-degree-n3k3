
# c8_check.py -- C8 re-done with the referee's own gain matrix, state classes and potential search; runaway walk exhibited.
# Only the SAMPLE RECIPE (seed 3172, same mixture of points) is taken from code/p317_real_states.py so that the counts are comparable.
import sys, json, itertools, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
PKG = sys.argv[1] if len(sys.argv) > 1 else '/home/claude/pkg/linking-review-2026-12-09'
U = np.array(json.load(open(PKG + '/code/p316_realised_configs.json'))['k5|.+-+-+']['vectors']); P, CH = U[:8], U[8:]
nrm = np.linalg.svd(P)[2][-1]; rng = np.random.default_rng(3172)
def near(nn):
    t = rng.standard_normal((nn, 4)); t -= (t @ nrm)[:, None] * nrm; t /= np.linalg.norm(t, axis=1, keepdims=True)
    phi = rng.choice([-1, 1], nn) * (np.pi / 2) * 10 ** (-rng.uniform(0, 2.5, nn)); return np.cos(phi)[:, None] * t + np.sin(phi)[:, None] * nrm
X = np.vstack([CH, near(4000), rng.standard_normal((800, 4)), CH[rng.integers(0, 6, 1200)] + rng.standard_normal((1200, 4)) * rng.choice([0.05, 0.1, 0.2, 0.5], 1200)[:, None]])
X /= np.linalg.norm(X, axis=1, keepdims=True); N = len(X); I4 = np.eye(4)
# ---- own gain matrix: det(u,v,x,y) = x^T M y with M[c,d] = det(u,v,e_c,e_d);  det(u,v,w,y) = a.y with a[d] = det(u,v,w,e_d)
def bil(u, v): return np.array([[np.linalg.det(np.array([u, v, I4[c], I4[d]])) for d in range(4)] for c in range(4)])
def lin(u, v, w): return np.array([np.linalg.det(np.array([u, v, w, I4[d]])) for d in range(4)])
W = np.zeros((N, N), np.int8)
for i in range(1, 7):
    g = np.sign(X @ bil(P[i], P[i + 1]) @ X.T); s0 = np.sign(X @ bil(P[0], P[i + 1]) @ X.T); s1 = np.sign(X @ bil(P[i], P[0]) @ X.T)
    a = np.sign(X @ lin(P[i], P[i + 1], P[0]))            # det(Pi,Pi+1,P0,K) = a.K ;  det(Pi,Pi+1,J,P0) = -a.J
    ok = (s0 == -g) & (s1 == -g) & (a[None, :] == -g) & (-a[:, None] == -g); W += (g * ok).astype(np.int8)
ii = rng.integers(0, N, 20000); jj = rng.integers(0, N, 20000); keep = ii != jj
chk = sum(sink(P[0], P[i], P[i + 1], X[ii], X[jj]) for i in range(1, 7))
print('N', N, '; gain matrix vs direct sink test on 20,000 random pairs: mismatches', int((chk[keep] != W[ii, jj][keep]).sum()), '; gain value counts', dict(zip(*[x.tolist() for x in np.unique(W[~np.eye(N, dtype=bool)], return_counts=True)])))
# ---- states
tri = list(itertools.combinations(range(8), 3)); tix = {t: k for k, t in enumerate(tri)}
SG = np.stack([np.sign(X @ lin(*P[list(t)])) for t in tri], 1).astype(np.int8)                    # sign det(P_a,P_b,P_c,X)
tets = list(itertools.combinations(range(8), 4)); TAU = np.zeros((N, 70), np.int8); TAUp = np.zeros((N, 70), np.int8)
for k, T in enumerate(tets):                                                                       # X in cone T  <=>  replacing any vertex by X keeps sign det T
    o = np.sign(np.linalg.det(P[list(T)])); rep = np.stack([SG[:, tix[T[:m] + T[m + 1:]]] * (-1) ** (3 - m) for m in range(4)], 1)   # det(T with T[m] -> X)
    TAUp[:, k] = np.all(rep == o, 1); TAU[:, k] = np.all(rep == -o, 1)
sel = lambda names: SG[:, [tix[tuple(int(c) for c in n)] for n in names]]
J13 = ['012', '016', '017', '023', '034', '045', '056', '067', '123', '456', '567', '345', '136']; fan = sel(['012', '023', '034', '045', '056', '067'])
print('distinct full sign vectors (cells):', len(np.unique(SG, axis=0)), '; points in some base tetrahedron cone:', int(TAUp.any(1).sum()), ', antipode in some:', int(TAU.any(1).sum()))
Wp = W.astype(np.int16) - 2; Wp[np.eye(N, dtype=bool)] = -99
def potential(cls, want_walk=False):
    """least two-register potential on the quotient by cls; edges = max over real pairs. Returns verdict, #classes, runaway walk (list of (x,y,gain))"""
    u, inv = np.unique(cls, axis=0, return_inverse=True); inv = inv.ravel(); C = len(u)
    o = np.argsort(inv, kind='stable'); st = np.searchsorted(inv[o], np.arange(C)); Ws = Wp[o][:, o]
    Wq = np.maximum.reduceat(np.maximum.reduceat(Ws, st, axis=0), st, axis=1)
    O = np.full(C, -99, np.int32); E = np.zeros(C, np.int32); hist = []
    for it in range(200):
        candO = E[:, None] + Wq; candE = O[:, None] + Wq; O2 = np.maximum(O, candO.max(0)); E2 = np.maximum(E, candE.max(0))
        hist.append((O.copy(), E.copy()))
        if O2.max() > 1 or E2.max() > 2:
            walk = []
            if want_walk:                                   # backtrack through the layers
                if O2.max() > 1: b = int(np.argmax(O2)); par = 0; val = int(O2[b])
                else: b = int(np.argmax(E2)); par = 1; val = int(E2[b])
                layer = len(hist) - 1
                while True:
                    Oc, Ec = hist[layer]; src = Ec if par == 0 else Oc; a = int(np.argmax(src + Wq[:, b])); w = int(Wq[a, b])
                    A_ = np.nonzero(inv == a)[0]; B_ = np.nonzero(inv == b)[0]; sub = Wp[np.ix_(A_, B_)]; r, c = np.unravel_index(np.argmax(sub), sub.shape)
                    walk.append((a, b, int(A_[r]), int(B_[c]), w + 2)); val -= w; b = a; par = 1 - par
                    if par == 1 and val == 0: break         # reached an even node with value 0 = free start
                    while layer > 0 and (hist[layer - 1][1 if par == 1 else 0][b] == (hist[layer][1 if par == 1 else 0][b])): layer -= 1
                    if layer == 0 and par == 0: break
                walk.reverse()
            return 'NO POTENTIAL', C, walk
        if (O2 == O).all() and (E2 == E).all(): return 'EXISTS', C, []
        O, E = O2, E2
    return 'UNDECIDED', C, []
res = {}
for name, cls in [('each point', np.arange(N)[:, None]), ('six fan signs', fan), ('J13', sel(J13)), ("fan + membership of J / -J in the 70 base tetrahedra", np.hstack([fan, TAU, TAUp])), ('all 56 signs', SG)]:
    v, C, _ = potential(cls); res[name] = (v, C); print(f'{name}: {v}, classes {C}')
# ---- runaway walk for the tetrahedron-membership state
cls = np.hstack([fan, TAU, TAUp]); v, C, walk = potential(cls, want_walk=True)
print('runaway walk on the (fan + tetrahedron membership) state; each step a REAL pair (x -> y) with its exact gain, recomputed with the direct sink test:')
tot = 0; prev_y = None; glue_same = 0
for (a, b, x, y, g) in walk:
    gd = int(sum(sink(P[0], P[i], P[i + 1], X[x], X[y]) for i in range(1, 7))); tot += gd - 2
    md = min(abs(np.linalg.det(np.array(G))) for i in range(1, 7) for G in [[P[i], P[i + 1], X[x], X[y]], [P[0], P[i + 1], X[x], X[y]], [P[i], P[0], X[x], X[y]], [P[i], P[i + 1], P[0], X[y]], [P[i], P[i + 1], X[x], P[0]]])
    same = (prev_y == x); glue_same += bool(same) if prev_y is not None else 0
    print(f'   class {a} -> class {b}: point {x} -> point {y}, gain {gd} (matrix {g}), smallest deciding |det| {md:.1e}; start point equals previous end point: {same if prev_y is not None else "-"}; same state as previous end: {bool((cls[x] == cls[prev_y]).all()) if prev_y is not None else "-"}')
    prev_y = y
k = len(walk); print(f'   steps {k}, sum of (gain - 2) = {tot}, cap for {"odd" if k % 2 else "even"} length = {1 if k % 2 else 2}; total gain {tot + 2 * k} vs L_3({k}) = {3 * ((k + 2) // 2) + (k - 1) // 2}; steps glued at the same real point: {glue_same} of {k - 1}')
