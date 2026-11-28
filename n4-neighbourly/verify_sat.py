"""Re-run of the SAT statements of the README with oracle.py (fresh CaDiCaL instance per sphere).
usage: python3 verify_sat.py small     (V <= 9 neighbourly, the special spheres, polytope types and cyclic polytopes; a few minutes)
       python3 verify_sat.py all10 [worker nworkers]   (degree 9 on all 3,540 neighbourly 10-vertex spheres, and
                                    degree 8 / 7 where needed; about 20 minutes on one core)"""
import json, sys, itertools, collections
from fractions import Fraction as Fr
from oracle import possible, max_possible
def hull_facets(A):
    """facets of conv(A) for integer points in general position in R^4, exact"""
    def det(M):
        M = [[Fr(x) for x in r] for r in M]; n = len(M); d = Fr(1)
        for i in range(n):
            p = next((r for r in range(i, n) if M[r][i] != 0), None)
            if p is None: return Fr(0)
            if p != i: M[i], M[p] = M[p], M[i]; d = -d
            d *= M[i][i]
            for r in range(i + 1, n):
                f = M[r][i] / M[i][i]
                for c in range(i, n): M[r][c] -= f * M[i][c]
        return d
    N = len(A); out = []
    for G in itertools.combinations(range(N), 4):
        s = {(det([[1] + list(A[i]) for i in G + (j,)]) > 0) for j in range(N) if j not in G}
        if len(s) == 1: out.append(G)
    return out
mode = sys.argv[1]
if mode == "small":
    for V, expect in ((6, {1: 1}), (7, {3: 1}), (8, {3: 4}), (9, {5: 38, 6: 12})):
        c = collections.Counter(max_possible(V, F) for F in json.load(open(f"data/neighbourly_{V}.json")))
        print(f"neighbourly V = {V}: largest possible degree -> number of spheres: {dict(c)}  bound floor(V(V-3)/8) = {V*(V-3)//8}", "ok" if dict(c) == expect else "MISMATCH")
    N10 = json.load(open("data/neighbourly_10.json"))
    for i in (73, 74, 943): print(f"neighbourly V = 10, sphere {i}: largest possible degree", max_possible(10, N10[i]))
    for fn, d in (("polytope_N10_deg8", 8), ("polytope_N12_deg11", 11), ("polytope_N14_deg16", 16)):
        A = json.load(open(f"data/{fn}.json"))["A"]; F = hull_facets(A)
        print(f"{fn}: {len(F)} facets; degree {d} possible: {possible(len(A), F, d)}; degree {d+1} possible: {possible(len(A), F, d+1)}")
    R = json.load(open("data/record_spheres_V12_V14.json"))
    for V, F, d in ((10, json.load(open("data/sphere_deg9.json"))["facets"], 9), (12, R["V12_deg13_facets"], 13), (14, R["V14_deg17_facets"], 17)):
        print(f"record sphere V = {V}: degree {d} possible: {possible(V, F, d)}; degree {d+1} possible: {possible(V, F, d+1)}")
    def cyclic(V):                                       # Gale evenness
        return [S for S in itertools.combinations(range(V), 4)
                if all(sum(1 for s in S if i < s < j) % 2 == 0 for i in range(V) for j in range(V) if i < j and i not in S and j not in S)]
    for V, d in ((9, 6), (11, 10), (13, 15)):
        F = cyclic(V); print(f"cyclic polytope C({V},4): {len(F)} facets; degree {d} possible: {possible(V, F, d)}; degree {d+1} possible: {possible(V, F, d+1)}")
else:
    w = int(sys.argv[2]) if len(sys.argv) > 2 else 0; nw = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    c = collections.Counter(); eight = []
    for i, F in enumerate(json.load(open("data/neighbourly_10.json"))):
        if i % nw != w: continue
        assert not possible(10, F, 9), f"degree 9 possible on sphere {i}?!"
        if possible(10, F, 8): c[8] += 1; eight.append(i)
        elif possible(10, F, 7): c[7] += 1
        else:
            assert possible(10, F, 6); c[6] += 1
    print(f"worker {w} of {nw}: degree 9 impossible on all {sum(c.values())} spheres; largest possible degree: {dict(c)}; degree 8 on spheres {eight}")
