
"""P417 control (iii): independent recheck of chiro417.c records.  Cells, positive sets and crossing pairs come from the referee's
core17 (Chi from the sign table); the optimisation is a numpy brute force over ALL 2^P sign patterns (no DFS, no MILP).
usage: python check417.py N RECORDFILE [RECORDFILE ...] --n-sample K --seed S --all-of FILE(optional)  -> prints mismatches"""
import sys, os, itertools, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ref17'))
from core17 import Chi, crossing, all_cells, changes
import numpy as np
def tab_from_mask(N, mask):
    tab = {}
    for c in range(N):
        for b in range(c):
            for a in range(b):
                q = c * (c - 1) * (c - 2) // 6 + b * (b - 1) // 2 + a
                tab[(a, b, c)] = -1 if (mask >> q) & 1 else 1
    return tab
def Bn(n): return sum((j - 1) // 2 for j in range(3, n + 1))
def phi_sub(chi, vs):
    """Phi_edge of the path through labels vs: positive sets and cells inside vs only"""
    pos = sorted(S for S in chi.positive() if set(S) <= set(vs))
    H, _ = crossing(chi, vs)
    cells = [c for T, c in all_cells(chi).items() if set(T) <= set(vs)]
    return brute(pos, cells, H, [])[0]
def brute(pos, cells, H, forms):
    P = len(pos); ix = {S: q for q, S in enumerate(pos)}
    E = ((np.arange(1 << P)[:, None] >> np.arange(P)[None, :]) & 1) * 2 - 1 if P else np.zeros((1, 0), dtype=int)
    ok = np.ones(E.shape[0], dtype=bool)
    for c in cells:
        cols = [ix[S] for S in c]; A = E[:, cols]; ch = (A != np.roll(A, -1, axis=1)).sum(axis=1); ok &= ch <= 2
    E = E[ok]
    hv = np.zeros(P, dtype=int)
    for S, io in H.items(): hv[ix[S]] = io
    X = E @ hv
    if forms:
        Fm = np.zeros((len(forms), P), dtype=int)
        for l, D in enumerate(forms):
            for S, v in D.items(): Fm[l, ix[S]] = v
        mn = (E @ Fm.T).min(axis=1)
        return int(X.max()), int(mn.max()), int(mn[X == X.max()].max()), int(ok.sum())
    return int(X.max()), None, None, int(ok.sum())
def evaluate(N, mask):
    chi = Chi(N, tab_from_mask(N, mask)); pos = sorted(chi.positive()); H, _ = crossing(chi); full = list(range(N))
    cells = list(all_cells(chi).values()); forms = []
    for l in range(N - 1):
        Hm, _ = crossing(chi, full[:l] + full[l + 2:]); D = dict(H)
        for S, io in Hm.items(): D[S] = D.get(S, 0) - io
        forms.append({S: v for S, v in D.items() if v != 0})
    phi, M2, vopt, nf = brute(pos, cells, H, forms)
    vmin = min(phi - phi_sub(chi, full[:l] + full[l + 2:]) for l in range(N - 1))
    return dict(U=len(H), P=len(pos), cells=len(cells), phi=phi, M2=M2, v2opt=vopt, vmin=vmin, nfeas=nf)
if __name__ == '__main__':
    N = int(sys.argv[1]); args = sys.argv[2:]; files = []; ns = 300; seed = 417; allof = []
    while args:
        a = args.pop(0)
        if a == '--n-sample': ns = int(args.pop(0))
        elif a == '--seed': seed = int(args.pop(0))
        elif a == '--all-of': allof.append(args.pop(0))
        else: files.append(a)
    recs = [l for f in files for l in open(f) if l.startswith('chi=')]
    rng = random.Random(seed); pick = rng.sample(recs, min(ns, len(recs)))
    for f in allof: pick += [l for l in open(f) if l.startswith('chi=')]
    bad = 0
    for l in pick:
        d = dict(kv.split('=') for kv in l.split())
        r = evaluate(N, int(d['chi'], 16))
        mm = [k for k in r if int(d[k]) != r[k]]
        if mm: bad += 1; print('MISMATCH', l.strip(), r)
    print('check417: N %d, %d records rechecked (%d sampled with seed %d from %d, plus %d listed), mismatches %d; fields U P cells phi M2 v2opt vmin nfeas'
          % (N, len(pick), min(ns, len(recs)), seed, len(recs), len(pick) - min(ns, len(recs)), bad))
