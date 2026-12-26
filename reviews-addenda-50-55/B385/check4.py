# B385 claim 4: exact check of stored realisations (fractions / integers only)
import json, sys
from fractions import Fraction as Fr
from itertools import combinations
from geom import *
D = "/home/claude/blitz-D-2026-12-26/step5/cp-break/"
files = ["rule_real_2_2","rule_real_3_2","rule_real_3_3","rule_real_4_3","rule_ordered_2_2","rule_ordered_3_2","rule_ordered_3_3"] + ["r2_m%d"%m for m in range(15,21)]
for f in files:
    J = json.load(open(D+f+".json"))
    z = [tuple(p) for p in J["z"]]; s = J["s"]; t = J["t"]; m = J["m"]
    assert all(isinstance(v, int) for p in z for v in p) and all(isinstance(v, int) for v in s+t)
    assert len(z) == m == len(s) == len(t)
    d = [t[i]-s[i] for i in range(m)]
    fam = [tuple(sorted(T)) for T in J["family"]]
    conv = strictly_convex(z)
    ivs = [clip01(life(z, s, d, T)) for T in fam]
    allocc = all(iv is not None for iv in ivs)
    distinct = len(set(fam)) == len(fam)
    share = max([len(set(T) & set(U)) for T, U in combinations(fam, 2)])
    print("%-18s m=%2d convex=%s family=%2d distinct=%s all_lower_face_in_(0,1)=%s max_common_corners=%d" % (f, m, conv, len(fam), distinct, allocc, share), end="")
    if f.startswith("rule"):
        A, R = map(int, f.split("_")[2:4])
        w, A, B, C = honey_walk(A, R)
        assert m == A+B+C
        mem = [to_idx(x, A, B) for x in w if sum(x) == A+C+2]
        print("  family==rule members:", set(mem) == set(fam), end="")
        iv = {T: clip01(life(z, s, d, T)) for T in mem}
        if all(iv[T] is not None for T in mem):
            # order of time: overlapping interiors -> disjoint intervals; test existence of increasing times in walk order
            ok = all(iv[mem[j]][0] < iv[mem[i]][1] for i in range(len(mem)) for j in range(i+1))
            order_by_lo = sorted(mem, key=lambda T: iv[T][0])
            print("  increasing times exist in walk order:", ok, " members sorted by start == walk order:", order_by_lo == mem, end="")
        if f.startswith("rule_ordered") or True:
            sw = central_sweep(z, s, d, A, A+B)
            # sweep inside (0,1)
            inside = [(clip01(i_), T) for i_, T in sw if clip01(i_) is not None]
            seq = [T for _, T in inside]
            tiles = all(inside[i][0][1] == inside[i+1][0][0] for i in range(len(inside)-1)) and inside[0][0][0] == 0 and inside[-1][0][1] == 1
            W = [to_idx(x, A, B) for x in w]
            # is W a subsequence of seq ?
            it = iter(seq); sub = all(any(x == y for y in it) for x in W)
            print("\n    exact sweep of central triangles in (0,1): %d triangles, intervals tile (0,1): %s; whole walk (%d) == sweep: %s; walk is subsequence of sweep: %s" % (len(seq), tiles, len(W), seq == W, sub))
            def nm(T): return (T[0]+1, T[1]-A+1, T[2]-A-B+1)
            print("    sweep:", [nm(T) for T in seq])
            allsw = [T for _, T in sw]
            it = iter(allsw); sub2 = all(any(x == y for y in it) for x in W)
            print("    sweep over ALL real theta: %d triangles; walk is subsequence: %s" % (len(allsw), sub2), end="")
    print()
