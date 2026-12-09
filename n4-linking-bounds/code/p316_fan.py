# P316 (2026-12-09, Fable 5.2): the fan reading of rung 3, on REAL vector configurations in R^4 (numpy only, no SAT).
#  (1) sink at row i with sign g  <=>  the arc from -J to -K pierces the triangle (0,i,i+1) with sign g          [mode: ident]
#  (2) tetrahedron (surface-swap) lemma: signed piercings of the 4 faces of a tetrahedron T by an arc x->y
#      sum to  -o(T) * ([y in cone T] - [x in cone T])                                                           [mode: ident]
#  (3) exact-pattern feasibility search by gradient descent on the determinant sign conditions                   [mode: feas PAT PAT ...]
#      e.g.  python3 p316_fan.py feas .+.+.+ +.+.+.            (3 3, gain 6)
#            python3 p316_fan.py feas +.+.+. .+-+-+ +.+.+.     (3 1 3, gain 7)
#            python3 p316_fan.py feas +.+.+. .+-+-+ +.+.+. .+-+-+ +.+.+.   (gain 11; add steps=2500)
# Run of record: Claude Science kernel on Bear's PC, 12-09 ~10:30-11:40 PT; realised vectors in p316_realised_configs.json.
import sys, json, itertools, numpy as np
def col_gains(P, C):
    out = []
    for m in range(1, len(C)):
        pat = []
        for i in range(1, 7):
            G = [P[i], P[i+1], C[m-1], C[m]]; g = np.sign(np.linalg.det(np.array(G))); ok = True
            for a in range(4):
                H = list(G); H[a] = P[0]
                if np.sign(np.linalg.det(np.array(H))) != -g: ok = False; break
            pat.append(int(g) if ok else 0)
        out.append(pat)
    return out
def pierce(u, v, w, x, y):   # signed piercing of triangle (u,v,w) by the arc x -> y: cone(u,v,w) meets cone(x,y)
    k = np.linalg.svd(np.array([u, v, w, x, y]).T)[2][-1]
    if k[0] < 0: k = -k
    if not (k[0] > 0 and k[1] > 0 and k[2] > 0 and k[3] < 0 and k[4] < 0): return 0
    return int(np.sign(np.linalg.det(np.array([u, v, w, y]))))
def incone(T, x): return int(np.all(np.linalg.solve(np.array(T).T, x) > 0))
def ident(n=20000, seed=5):
    r = np.random.default_rng(seed); c = {}; bad = nz = 0
    for t in range(n):
        P = r.standard_normal((8, 4)); C = r.standard_normal((2, 4)); pat = col_gains(P, C)[0]
        for i in range(1, 7):
            key = (pat[i-1], pierce(P[0], P[i], P[i+1], -C[0], -C[1])); c[key] = c.get(key, 0) + 1
        T = r.standard_normal((4, 4)); x, y = r.standard_normal((2, 4)); o = np.sign(np.linalg.det(T)); a, b, cc, d = T
        S = pierce(b, cc, d, x, y) - pierce(a, cc, d, x, y) + pierce(a, b, d, x, y) - pierce(a, b, cc, x, y)
        rhs = -o * (incone(T, y) - incone(T, x)); bad += (S != rhs); nz += (rhs != 0)
    print("(sink sign, fan piercing sign) counts:", c); print(f"tetrahedron lemma violations {bad}/{n} (nonzero rhs {nz})")
def build_idx(k):
    cells = [(i, i+1, 8+m-1, 8+m) for m in range(1, k+1) for i in range(1, 7)]; IDX = np.zeros((len(cells), 5, 4), int)
    for c, G in enumerate(cells):
        IDX[c, 0] = G
        for a in range(4): H = list(G); H[a] = 0; IDX[c, a+1] = H
    return IDX
def exact(U, IDX, k):
    d = np.sign(np.linalg.det(U[:, IDX])); g = d[..., 0]; return (g * np.all(d[..., 1:] == -g[..., None], axis=-1)).astype(int)
def sig(x): return 1/(1+np.exp(-np.clip(x, -50, 50)))
def feas2(pats, R=192, steps=1500, seed=0, lr=0.03, lam=3.0):
    k = len(pats); n = 9 + k; IDX = build_idx(k); r = np.random.default_rng(seed); req = np.zeros((6*k, 5)); tgt = np.zeros(6*k, int)
    for m, p in enumerate(pats):
        for i, ch in enumerate(p):
            if ch == '+': req[6*m+i] = [1, -1, -1, -1, -1]; tgt[6*m+i] = 1
            if ch == '-': req[6*m+i] = [-1, 1, 1, 1, 1]; tgt[6*m+i] = -1
    free = (tgt == 0); U = r.standard_normal((R, n, 4)); U /= np.linalg.norm(U, axis=-1, keepdims=True)
    m1 = np.zeros_like(U); m2 = np.zeros_like(U); rr = np.arange(R)[:, None]; flat = IDX.reshape(-1)[None, :]; hit = np.zeros(R, bool); keep = None
    for t in range(steps):
        kappa = 20 * (25 ** (t/steps)); M = U[:, IDX]; d = np.linalg.det(M)
        gd = (req != 0) * (-kappa * req) * sig(-kappa * req * d)
        s = kappa * d; p0 = sig(s[..., 0]); pa = sig(-s[..., 1:]); pos = p0 * pa.prod(-1); n0 = 1 - p0; na = 1 - pa; neg = n0 * na.prod(-1)
        g2 = np.zeros_like(d); g2[..., 0] = pos*(1-p0) - neg*(1-n0); g2[..., 1:] = -pos[..., None]*(1-pa) + neg[..., None]*(1-na)
        gd = gd + lam * kappa * g2 * free[None, :, None]
        dM = (gd * d)[..., None, None] * np.swapaxes(np.linalg.inv(M), -1, -2)
        g = np.zeros_like(U); np.add.at(g, (rr, flat), dM.reshape(R, -1, 4)); g -= (g * U).sum(-1, keepdims=True) * U
        m1 = 0.9*m1 + 0.1*g; m2 = 0.999*m2 + 0.001*g*g
        U = U - lr * (m1/(1-0.9**(t+1))) / (np.sqrt(m2/(1-0.999**(t+1))) + 1e-9); U /= np.linalg.norm(U, axis=-1, keepdims=True)
        if t % 50 == 49 or t == steps - 1:
            e = (exact(U, IDX, k) == tgt[None]).all(1); hit |= e
            if e.any() and keep is None: keep = U[int(np.argmax(e))].copy()
    return int(hit.sum()), keep
if __name__ == "__main__":
    if sys.argv[1] == "ident": ident()
    else:
        pats = [a for a in sys.argv[2:] if '=' not in a]; kw = {a.split('=')[0]: int(a.split('=')[1]) for a in sys.argv[2:] if '=' in a}
        h, U = feas2(pats, **kw); print("exact hits", h)
        if U is not None: print("independent recheck:", col_gains(U[:8], U[8:])); print(json.dumps(U.tolist()))
