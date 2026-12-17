# Referee's own partition check (independent of verify_leaves.check_partition):
#  (1) every cube contains the root literals and only heptagon variables, no repeated variable;
#  (2) pairwise disjoint (two cubes are disjoint iff some variable has opposite literals) -- all pairs, numpy;
#  (3) total volume sum 2^(35-|cube|) == 2^(35-|root|).  (2)+(3) <=> exact partition of the root cube.
#  (4) sanity: every GP heptagon of H.bin in the root cube lies in exactly one leaf; per-leaf counts == recorded nH.
import json, sys, itertools, numpy as np
from fractions import Fraction
lexS = list(itertools.combinations(range(9), 4))
H7 = [S for S in lexS if max(S) <= 6]
bit = {lexS.index(S) + 1: i for i, S in enumerate(H7)}   # project var -> bit (rate.c hvars order)
assert lexS[22 - 1] == (0, 2, 3, 4) and lexS[1 - 1] == (0, 1, 2, 3)
print("var 22 =", lexS[21], " var 1 =", lexS[0])
Hs = np.fromfile('/home/claude/review42/docs/p496work/runs/hbin/H.bin', dtype=np.uint64)
print("H.bin heptagons:", len(Hs))
for fn in sys.argv[1:]:
    lines = [json.loads(l) for l in open(fn)]; hdr = lines[0]; Lv = lines[1:]
    root = hdr['root']
    pos = np.zeros(len(Lv), dtype=np.uint64); neg = np.zeros(len(Lv), dtype=np.uint64)
    vol = Fraction(0); ok1 = True
    for i, x in enumerate(Lv):
        c = x['cube']
        if len({abs(l) for l in c}) != len(c) or any(abs(l) not in bit for l in c) or any(r not in c for r in root): ok1 = False
        for l in c:
            if l > 0: pos[i] |= np.uint64(1 << bit[l])
            else: neg[i] |= np.uint64(1 << bit[-l])
        vol += Fraction(1, 2 ** len(c))
    overl = 0
    for i in range(len(Lv) - 1):
        d = (pos[i] & neg[i + 1:]) | (neg[i] & pos[i + 1:])
        overl += int(np.count_nonzero(d == 0))
    rootvol = Fraction(1, 2 ** len(root))
    print(fn.split('/')[-1], "leaves", len(Lv), "root", root, "| literals ok:", ok1, "| overlapping pairs:", overl,
          "| volume/2^35 =", vol, "root volume/2^35 =", rootvol, "| EXACT PARTITION:", ok1 and overl == 0 and vol == rootvol)
    # coverage of GP heptagons in the root cube
    rp = np.uint64(sum(1 << bit[l] for l in root if l > 0)); rn = np.uint64(sum(1 << bit[-l] for l in root if l < 0))
    Hr = Hs[((Hs & rp) == rp) & ((~Hs & rn) == rn)]
    cnt = np.zeros(len(Hr), dtype=np.int32); per = np.zeros(len(Lv), dtype=np.int64)
    for i in range(len(Lv)):
        m = ((Hr & pos[i]) == pos[i]) & ((~Hr & neg[i]) == neg[i])
        cnt += m; per[i] = int(m.sum())
    nH = np.array([x.get('nH', -1) for x in Lv])
    print("   GP heptagons in root cube:", len(Hr), " covered exactly once:", int((cnt == 1).sum()), " uncovered:", int((cnt == 0).sum()),
          " multiply:", int((cnt > 1).sum()), " per-leaf counts == recorded nH:", bool((per == nH).all()), " leaves with 0 GP heptagons:", int((per == 0).sum()))
