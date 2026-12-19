import random
from geom import *
rng = random.Random(651)

# consistency of lk_S3 with lk_R3 through the hemisphere lift, p-independence, symmetry
mm = 0; cnt = 0
for it in range(400):
    L = rng.randint(3, 7); n = rng.randint(3, 7)
    A = rand_poly(L, 3, 20, rng); B = rand_poly(n, 3, 20, rng)
    try:
        l3 = lk_R3(A, B); s1 = lk_S3(lift(A), lift(B)); s2 = lk_S3(lift(A), lift(B), p=(-3, 1000003, 77, -5551))
        s3 = lk_S3(lift(B), lift(A))
    except Degenerate:
        continue
    cnt += 1
    if not (s1 == s2 == s3): mm += 1
    if s1 != l3: mm += 1
print("lift consistency tests", cnt, "mismatches", mm)

# T2: on S^3 random polygons, 1/2 sum lune counts vs lk(A,B) - lk(A,aB)
cnt = mm = 0; signs = set(); viol = 0; nzab = 0; same_sign = 0; antis = 0
for it in range(3000):
    L = rng.randint(3, 9); n = rng.randint(3, 9)
    A = rand_poly(L, 4, rng.choice([5, 30, 1000]), rng); B = rand_poly(n, 4, rng.choice([5, 30, 1000]), rng)
    if any(all(x == 0 for x in v) for v in A + B): continue
    try:
        lab = lk_S3(A, B); laab = lk_S3(A, neg(B)); C, K = lune_counts_S3(A, B)
        # p-independence spot check
        if it % 10 == 0:
            assert lab == lk_S3(A, B, p=(11, -13, 17, 19))
    except Degenerate:
        continue
    cnt += 1
    S = sum(map(sum, C))
    lam = lab - laab
    if S == 2*lam: signs.add(1)
    elif S == -2*lam: signs.add(-1)
    else: mm += 1
    if 2*abs(lam) > min((L//2)*n, L*(n//2)): viol += 1
    if laab != 0: nzab += 1
    if lab * laab > 0: same_sign += 1
    for j in range(n):
        col = sum(C[i][j] for i in range(L)); kk = sum(K[i][j] for i in range(L))
        assert kk % 2 == 0 and abs(col) <= kk // 2 <= L // 2
print(f"T2: tests={cnt}, identity mismatches={mm}, sign={signs}, Theorem B violations={viol}, lk(A,aB)!=0: {nzab}, same strict sign: {same_sign}")

# antipodally symmetric A: Lambda == 0 identically?
z = 0; tot = 0
for it in range(300):
    m = rng.randint(2, 4); half = rand_poly(m, 4, 20, rng); A = half + neg(half)
    B = rand_poly(rng.randint(3, 7), 4, 20, rng)
    try:
        lab = lk_S3(A, B); laab = lk_S3(A, neg(B))
    except Degenerate:
        continue
    tot += 1; z += (lab == laab)
print(f"antipodally symmetric A (L even): lk(A,B)==lk(A,aB) in {z}/{tot}")
