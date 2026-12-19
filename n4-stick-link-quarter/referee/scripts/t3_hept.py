import json, random
from geom import *
rng = random.Random(3)
d = json.load(open('/home/claude/review65/repo/n4-linking-bounds/referee/c6_break_n7_planar.json'))
S = 10**6
for m in sorted(d, key=int):
    w = d[m]['witness']
    for trial in range(3):
        A = [tuple(int(round(x*S)) + (rng.randint(-3, 3) if k == 3 else 0) for k, x in enumerate(v)) for v in w['A']]
        Bp = [tuple(int(round(x*S)) + rng.randint(-2, 2) for x in v) for v in w['Bprime']]
        try:
            l_pos = lk_S3(A, Bp); l_neg = lk_S3(A, neg(Bp))
            # orient so the extremal value is lk(A,B) > 0
            if abs(l_pos) >= abs(l_neg): B = Bp
            else: B = neg(Bp)
            lab = lk_S3(A, B)
            if lab < 0: A = A[::-1]; lab = -lab
            laab = lk_S3(A, neg(B))
            C, K = lune_counts_S3(A, B)
        except Degenerate:
            print(m, "degenerate"); continue
        L, n = len(A), len(B)
        bnd = min((L//2)*n, L*(n//2)) / 2
        print(f"m={m} trial{trial}: stored best={d[m]['best']} lk(A,B')={l_pos} lk(A,-B')={l_neg} | extremal lk(A,B)={lab}, lk(A,aB)={laab}, "
              f"Lambda={lab-laab}, halfsum={sum(map(sum,C))/2}, ThmB bound={bnd}, (B) bound={L*n/4}")
