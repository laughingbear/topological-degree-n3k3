#!/usr/bin/env python3
"""Referee's real-vector attacks.  A 'problem' is (npts, origin, cells); cells = list of ordered 4-tuples (i,i+1,J,K);
score(config) = sum over cells of sink sign seen from origin (circuit definition).  Hill-climbing with random restarts,
Gaussian perturbations of one or all points, decreasing step; keeps the best |score| (B1) or score (B3) found.
usage: attack_real.py b1 V  |  attack_real.py block V  |  attack_real.py hept k  |  attack_real.py adjacent
"""
import numpy as np, sys, time, itertools
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 12345)

def cells_b1(V):          # whole staircase
    return [(i, i + 1, j, j + 1) for i in range(1, V - 3) for j in range(i + 2, V - 1)]
def cells_block(V, t=0):  # block t: rows 3t+1..3t+3, all columns j>=i+2
    return [(i, i + 1, j, j + 1) for i in range(3 * t + 1, 3 * t + 4) for j in range(i + 2, V - 1)]
def cells_hept(k):        # heptagon 0..6, rows 1..5, k columns on points 7..7+k
    return [(i, i + 1, 7 + q, 8 + q) for q in range(k) for i in range(1, 6)]

class Problem:
    def __init__(self, npts, cells, origin=0):
        self.npts = npts; self.cells = cells; self.origin = origin
        quads = []
        for c in cells:
            quads.append(c)
            for a in range(4): quads.append(c[:a] + (origin,) + c[a + 1:])
        self.quads = np.array(quads)        # (5*ncells, 4)
    def score(self, C):
        """C: (..., npts, 4) -> signed sink sum (...)"""
        M = C[..., self.quads, :]                                  # (..., 5n, 4, 4)
        d = np.sign(np.linalg.det(M)).reshape(C.shape[:-2] + (len(self.cells), 5))
        g = d[..., 0]; reps = d[..., 1:]
        pos = (g == 1) & (reps == -1).all(-1); neg = (g == -1) & (reps == 1).all(-1)
        return pos.sum(-1) - neg.sum(-1)

def climb(P, restarts, iters, signed_abs=True, batch=64, log=None):
    best_val, best_C = -1, None; t0 = time.time()
    for r in range(restarts):
        C = rng.standard_normal((P.npts, 4)); C /= np.linalg.norm(C, axis=1, keepdims=True)
        val = P.score(C[None])[0]; cur = abs(val) if signed_abs else val
        step = 0.6
        for it in range(iters):
            cand = np.repeat(C[None], batch, 0)
            which = rng.integers(0, P.npts, batch); mask = rng.random(batch) < 0.3
            noise = rng.standard_normal((batch, P.npts, 4)) * step
            noise[~mask] = 0; noise[np.arange(batch), which] = rng.standard_normal((batch, 4)) * step
            cand += noise; cand /= np.linalg.norm(cand, axis=2, keepdims=True)
            v = P.score(cand); vv = np.abs(v) if signed_abs else v
            b = int(vv.argmax())
            if vv[b] >= cur:
                if vv[b] > cur: step = min(0.6, step * 1.2)
                C, cur = cand[b], vv[b]
            else: step = max(0.02, step * 0.97)
        if cur > best_val:
            best_val, best_C = cur, C.copy()
            if log: print(f'  restart {r}: new best {best_val} [{time.time()-t0:.0f}s]', flush=True)
    return best_val, best_C

if __name__ == '__main__':
    kind = sys.argv[1]
    if kind == 'b1':
        V = int(sys.argv[2]); P = Problem(V, cells_b1(V))
        U = (V - 4) * (V + 1) // 6; b = (V - 3) // 2; D = b * (b + 1) // 2
        val, C = climb(P, restarts=40, iters=400, log=True)
        print(f'B1 attack V={V}: largest |deg| found {val}; known max {D}; U(V) = {U}; exceeds U? {val > U}')
        np.save(f'/home/claude/review/best_b1_V{V}.npy', C)
    elif kind == 'block':
        V = int(sys.argv[2]); P = Problem(V, cells_block(V, 0))
        val, C = climb(P, restarts=40, iters=400, log=True)
        print(f'block attack V={V} (block 0, rows 1..3): largest block total found {val}; proof bound V-3 = {V-3}; exceeds? {val > V-3}')
    elif kind == 'hept':
        k = int(sys.argv[2]); P = Problem(8 + k, cells_hept(k))
        L7 = {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11}
        val, C = climb(P, restarts=40, iters=400, signed_abs=False, log=True)
        print(f'B3 real attack k={k}: largest gain found {val}; L_7({k}) = {L7.get(k)}; exceeds? {val > L7.get(k, 99)}')
    elif kind == 'adjacent':
        # partial-column bound: rows i, i+1 in one column never sinks of the same sign.  200,000 random 6-point cells.
        N = 200000; C = rng.standard_normal((N, 6, 4))        # points: 0=origin, 1=i, 2=i+1, 3=i+2, 4=J, 5=K
        P1 = Problem(6, [(1, 2, 4, 5)]); P2 = Problem(6, [(2, 3, 4, 5)])
        a = P1.score(C); b = P2.score(C)
        print(f'adjacent rows, {N} random cells: both +1: {int(((a==1)&(b==1)).sum())}, both -1: {int(((a==-1)&(b==-1)).sum())}, opposite nonzero: {int(((a*b)==-1).sum())}, one zero: {int(((a==0)^(b==0)).sum())}, both zero: {int(((a==0)&(b==0)).sum())}')
