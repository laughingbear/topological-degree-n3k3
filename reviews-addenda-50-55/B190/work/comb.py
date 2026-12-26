# Combinatorics of a facet list (own code, reader B)
from itertools import combinations
from collections import defaultdict

def analyse(F, V):
    F = [tuple(sorted(f)) for f in F]
    deg = defaultdict(int); fac_at = defaultdict(list)
    for f in F:
        for e in combinations(f, 2):
            deg[e] += 1; fac_at[e].append(f)
    E = len(deg)
    d3 = {}
    for e, k in deg.items():
        if k == 3:
            L = set()
            for f in fac_at[e]: L |= set(f) - set(e)
            assert len(L) == 3
            d3[e] = frozenset(L)
    m = [0]*7
    for f in F:
        j = sum(1 for e in combinations(f, 2) if e in d3)
        m[j] += 1
    # R2 and R1
    adj = defaultdict(list)
    for (a, b) in d3: adj[a].append(b); adj[b].append(a)
    def key(a, b): return (a, b) if a < b else (b, a)
    r2_share2 = 0; r2_share3 = 0; r2_fail = []; share3_pairs = 0
    for v in range(V):
        for u, w in combinations(adj[v], 2):
            s = len(d3[key(v, u)] & d3[key(v, w)])
            if s == 2:
                r2_share2 += 1
                if key(u, w) in d3: r2_fail.append((v, u, w))
            if s == 3:
                r2_share3 += 1
                if key(u, w) in d3: r2_fail.append((v, u, w, 'same'))
    r1_max = 0; r1_hist = defaultdict(int); side_sum = 0
    for e, L in d3.items():
        c = sum(1 for s in combinations(sorted(L), 2) if s in d3)
        r1_hist[c] += 1; side_sum += c
    return dict(V=V, E=E, F=len(F), E3=len(d3), m=m, r2_share2=r2_share2, r2_share3=r2_share3,
                r2_fail=r2_fail, r1_hist=dict(r1_hist), side_sum=side_sum, d3=d3, deg=deg)
