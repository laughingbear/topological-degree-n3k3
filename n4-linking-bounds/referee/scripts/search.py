
# search.py -- referee's adversarial search for large |lk| (simulated annealing on the integer linking number, many chains in parallel)
# lk is evaluated as the degree of the join map of A and B' at a fixed generic point p (B' = -B; B' ranges over all m-gons iff B does).
import sys, itertools, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
def tblock(X0, X1, Y0, Y1, p):
    T = np.stack(np.broadcast_arrays(X0, X1, Y0, Y1), axis=-1)
    co = np.linalg.solve(T, np.broadcast_to(p, T.shape[:-1])[..., None])[..., 0]
    return (np.all(co > 0, -1) * np.sign(np.linalg.det(T))).astype(np.int8)
def all_terms(A, B, p):
    return tblock(A[:, :, None], np.roll(A, -1, 1)[:, :, None], B[:, None], np.roll(B, -1, 1)[:, None], p)
def anneal(n, m, R=1000, steps=2000, seed=0, planar=False, A0=None, B0=None, T0=0.6, T1=0.03, freezeA=False, hemi=False):
    # hemi=True keeps A in the open hemisphere x1 > 0 and B' in x1 < 0, i.e. A and B = -B' lie in one open hemisphere: a link in R^3
    # (chart x -> (x2,x3,x4)/x1); note lk is evaluated for the pair (A, -B').
    r = np.random.default_rng(seed); p = r.standard_normal(4); p /= np.linalg.norm(p)
    A = r.standard_normal((R, n, 4)) if A0 is None else np.array(A0, float).copy(); B = r.standard_normal((R, m, 4)) if B0 is None else np.array(B0, float).copy()
    if planar: A[..., 3] = 0
    if hemi: A[..., 0] = np.abs(A[..., 0]) + 0.05; B[..., 0] = -np.abs(B[..., 0]) - 0.05
    A /= np.linalg.norm(A, axis=-1, keepdims=True); B /= np.linalg.norm(B, axis=-1, keepdims=True)
    t = all_terms(A, B, p); lk = t.sum((1, 2)).astype(int); best = lk.copy(); bA = A.copy(); bB = B.copy(); ar = np.arange(R)
    for s in range(steps):
        Tm = T0 * (T1 / T0) ** (s / steps); onA = (r.random() < n / (n + m)) and not freezeA
        sc = r.choice([0.01, 0.03, 0.1, 0.3, 1.0], R)[:, None]
        if onA:
            v = int(r.integers(n)); new = A[:, v] + sc * r.standard_normal((R, 4))
            if planar: new[:, 3] = 0
            if hemi: new[:, 0] = np.abs(new[:, 0]) + 0.02 * np.linalg.norm(new, axis=-1)
            new /= np.linalg.norm(new, axis=-1, keepdims=True); vm, vp = (v - 1) % n, (v + 1) % n
            X0 = np.stack([A[:, vm], new], 1)[:, :, None]; X1 = np.stack([new, A[:, vp]], 1)[:, :, None]
            nt = tblock(X0, X1, B[:, None], np.roll(B, -1, 1)[:, None], p); old = t[:, [vm, v], :]
        else:
            v = int(r.integers(m)); new = B[:, v] + sc * r.standard_normal((R, 4))
            if hemi: new[:, 0] = -np.abs(new[:, 0]) - 0.02 * np.linalg.norm(new, axis=-1)
            new /= np.linalg.norm(new, axis=-1, keepdims=True); vm, vp = (v - 1) % m, (v + 1) % m
            Y0 = np.stack([B[:, vm], new], 1)[:, None]; Y1 = np.stack([new, B[:, vp]], 1)[:, None]
            nt = tblock(A[:, :, None], np.roll(A, -1, 1)[:, :, None], Y0, Y1, p); old = t[:, :, [vm, v]]
        d = nt.sum((1, 2)).astype(int) - old.sum((1, 2)).astype(int); acc = (d >= 0) | (r.random(R) < np.exp(np.minimum(d, 0) / Tm))
        if onA: A[acc, v] = new[acc]; tt = t[:, [vm, v], :]; tt[acc] = nt[acc]; t[:, [vm, v], :] = tt
        else: B[acc, v] = new[acc]; tt = t[:, :, [vm, v]]; tt[acc] = nt[acc]; t[:, :, [vm, v]] = tt
        lk = lk + d * acc; imp = lk > best
        if imp.any(): best[imp] = lk[imp]; bA[imp] = A[imp]; bB[imp] = B[imp]
    return best, bA, bB
def verify(A, Bp, seed=1):
    """independent recount of one configuration: join degree at 3 fresh points, fan of A pierced by B', fan of B' pierced by A; min |det| over all 4-subsets"""
    r = np.random.default_rng(seed); ds = [joindeg(A, Bp, r.standard_normal(4)) for _ in range(3)]
    fa = lk_fanA(A, -Bp)                    # gains with columns B' = intersection of fan(A) with -B'
    allv = np.vstack([A, Bp]); allv = allv / np.linalg.norm(allv, axis=1, keepdims=True)
    md = min(abs(np.linalg.det(allv[list(s)])) for s in itertools.combinations(range(len(allv)), 4))
    return ds, fa, md
