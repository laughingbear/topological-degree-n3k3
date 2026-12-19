"""Exact-objective annealing for large |lk| (R^3 or S^3).  usage: anneal.py space L n steps seed
Objective: lk(A,B) (maximise), incremental via contribution matrix M[i][j] = I(tri_i, seg_j)."""
import sys, random, math
from geom import *
space, L, n, steps, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed)
dim = 3 if space == 'R3' else 4
P = (7919, -104729, 99991) if dim == 3 else (7919, -104729, 99991, 31337)
R = 1000
def term(A, B, i, j):
    if dim == 3: return seg_tri(B[j], B[(j+1) % n], P, A[i], A[(i+1) % L])
    return arc_tri_S3(B[j], B[(j+1) % n], P, A[i], A[(i+1) % L])
def full(A, B):
    return [[term(A, B, i, j) for j in range(n)] for i in range(L)]
best_overall = -10**9; best_conf = None
restarts = 0
bnd = min((L//2)*n, L*(n//2)) / 2
while restarts < 10**6:
    restarts += 1
    while True:
        A = rand_poly(L, dim, R, rng); B = rand_poly(n, dim, R, rng)
        try: M = full(A, B); break
        except Degenerate: pass
    cur = sum(map(sum, M)); T = 1.0
    per = steps
    for s in range(per):
        T = max(0.05, 1.5 * (1 - s / per))
        which = rng.random() < 0.5
        P2 = list(A if which else B); k = rng.randrange(L if which else n)
        scale = rng.choice([3, 30, 300])
        v = tuple(max(-5*R, min(5*R, x + rng.randint(-scale, scale))) for x in P2[k])
        if all(x == 0 for x in v): continue
        P2[k] = v
        try:
            if which:
                A2, B2 = P2, B; rows = [(k-1) % L, k]
                newrows = {i: [term(A2, B2, i, j) for j in range(n)] for i in rows}
                delta = sum(sum(newrows[i]) - sum(M[i]) for i in rows)
            else:
                A2, B2 = A, P2; cols = [(k-1) % n, k]
                newcols = {j: [term(A2, B2, i, j) for i in range(L)] for j in cols}
                delta = sum(sum(newcols[j]) - sum(M[i][j] for i in range(L)) for j in cols)
        except Degenerate:
            continue
        if delta >= 0 or rng.random() < math.exp(delta / T):
            if which:
                A = A2
                for i in rows: M[i] = newrows[i]
            else:
                B = B2
                for j in cols:
                    for i in range(L): M[i][j] = newcols[j][i]
            cur += delta
            if cur > best_overall:
                best_overall = cur; best_conf = (list(A), list(B))
    break_cond = restarts >= int(sys.argv[6]) if len(sys.argv) > 6 else restarts >= 3
    if break_cond: break
# verify best exactly from scratch, with another cone point
A, B = best_conf
chk = lk_S3(A, B, p=(13, -17, 19, 23)) if dim == 4 else lk_R3(A, B, p=(-31337, 2718, 999331))
extra = ""
if dim == 4:
    extra = f" lk(A,aB)={lk_S3(A, neg(B))}"
print(f"{space} L={L} n={n}: best lk={best_overall} (recheck {chk}) ThmA/R bound={bnd} (B)={L*n/4}{extra}", flush=True)
