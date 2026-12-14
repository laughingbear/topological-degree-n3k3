"""Controls for core17 / phiH: (1) phiH vs brute force over all 2^U patterns on random paths and random synthetic instances;
(2) candidate-rule for H-cells vs scanning every 6-set; (3) cell cycle order vs an independent geometric order (extreme rays of the
3-dim cone of nonnegative dependences, sorted by angle around an interior ray)."""
import sys, random, itertools, time, math
import numpy as np
from core17 import *
rng = random.Random(17)
log = open(sys.argv[1], 'w') if len(sys.argv) > 1 else sys.stdout
def P(*a): s = ' '.join(map(str, a)); print(s); log.write(s + '\n'); log.flush()

def brute(H, cells):
    Ss = sorted(H); best = None
    for mask in range(1 << len(Ss)):
        eta = {S: (-H[S] if mask >> q & 1 else H[S]) for q, S in enumerate(Ss)}
        if all(changes([eta[S] for S in c]) <= 2 for T, c in cells):
            v = sum(H[S] * eta[S] for S in Ss)
            if best is None or v > best: best = v
    return best

# (1a) real random paths N = 7..10 with U <= 15
n_ok = n_tot = 0
for trial in range(400):
    N = rng.choice([7, 8, 9, 10]); G = random_G(N, rng); chi = Chi.from_G(G); H, _ = crossing(chi)
    if len(H) > 15: continue
    cells = H_cells(chi, H)
    b = brute(H, cells); e = phiH_exact(H, cells)[0]
    n_tot += 1; n_ok += (b == e)
    if b != e: P('MISMATCH real', N, len(H), b, e)
P('(1a) phiH vs brute force on random real paths: %d/%d agree' % (n_ok, n_tot))
# (1b) synthetic: random iota, random cyclic lists of length 4..6 over U <= 14 variables
n_ok = 0
for trial in range(300):
    U = rng.randint(4, 14); H = {(q, 0, 0, 0): rng.choice([1, -1]) for q in range(U)}; Ss = sorted(H)
    cells = []
    for c in range(rng.randint(1, 12)):
        m = rng.randint(4, 6); vs = rng.sample(range(U), min(m, U)); cells.append((None, [Ss[v] for v in vs]))
    b = brute(H, cells); e = phiH_exact(H, cells)[0]; n_ok += (b == e)
    if b != e: P('MISMATCH synth', U, b, e)
P('(1b) phiH vs brute force on 300 synthetic instances: %d agree' % n_ok)

# (2) candidate rule vs all 6-sets
bad = 0; tot = 0
for trial in range(60):
    N = rng.choice([8, 9, 10, 11, 12]); G = random_G(N, rng); chi = Chi.from_G(G); H, _ = crossing(chi)
    a = H_cells(chi, H); b = H_cells(chi, H, all_sets=True); tot += 1
    if [x[0] for x in a] != [x[0] for x in b]: bad += 1
P('(2) H-cell candidates vs scanning all 6-sets: %d of %d paths differ' % (bad, tot))

# (3) geometric order of the cell cycle
def geo_order(G, T, subs):
    A = np.array([[float(x) for x in G[t]] for t in T]).T     # 3 x 6
    _, s, Vt = np.linalg.svd(A); K = Vt[3:].T                # 6 x 3 kernel basis
    rays = []
    for S in subs:
        # positive dependence on S, embedded in R^6
        idx = [T.index(x) for x in S]; sub = A[:, idx]; _, _, v = np.linalg.svd(sub); lam = v[-1]
        if lam.sum() < 0: lam = -lam
        full = np.zeros(6); full[idx] = lam; rays.append(K.T @ full)   # kernel coordinates
    rays = [r / np.linalg.norm(r) for r in rays]; w = sum(rays); w /= np.linalg.norm(w)
    e1 = rays[0] - (rays[0] @ w) * w; e1 /= np.linalg.norm(e1); e2 = np.cross(w, e1)
    ang = [math.atan2(r @ e2, r @ e1) % (2 * math.pi) for r in rays]
    return [subs[i] for i in sorted(range(len(subs)), key=lambda i: ang[i])]
def same_cyclic(a, b):
    n = len(a)
    if sorted(a) != sorted(b): return False
    for r in range(n):
        rot = b[r:] + b[:r]
        if rot == a or rot[::-1] == a or (rot[::-1][-1:] + rot[::-1][:-1]) == a: return True
    bb = b[::-1]
    for r in range(n):
        if bb[r:] + bb[:r] == a: return True
    return False
ncyc = nbad = 0
for trial in range(25):
    N = rng.choice([8, 9, 10]); G = random_G(N, rng); chi = Chi.from_G(G)
    for T, cyc in all_cells(chi).items():
        g = geo_order(G, T, cyc); ncyc += 1
        if not same_cyclic(cyc, g): nbad += 1
P('(3) combinatorial vs geometric cell order: %d of %d cycles differ' % (nbad, ncyc))
