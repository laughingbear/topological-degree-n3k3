# Version 3 checks (2026-12-06).
#  (A) Suspension construction (Theorem 1(2), due to Q. Wang): for each non-polytopal seed S_1, S_2, S_3 (10 vertices,
#      non-degenerate map of degree d), form the suspension with both apexes in the new colour 5, verify: 4-sphere,
#      map injective on every facet, cone pairs of opposite sign, degree 0, exactly f_3(K) negative facets; then
#      subdivide k of the negative cone facets (chosen once, under one fixed orientation; the first k and two random
#      k-subsets) and verify degree exactly k, injectivity on all facets and the recursive link/Euler checks, k = 1..f_3(K).
#  (B) Uniqueness (Proposition, due to Q. Wang): the non-edge graphs of K_6 and K_5 are triangle-free with a unique
#      perfect matching; all proper 5-colourings are enumerated and form one partition into colour classes.
#  (C) (added in v4) K_7 of Appendix A arises from K_5 by subdividing its two minority facets (relabelling given by Q. Wang).
#  In (A) the degree is checked with signs since v4: each subdivided complex is oriented to agree with the suspension on a
#  surviving facet, and all six signed counts must equal +k.
# Usage: python3 code/v3check.py   (reads data/examples.json; dimension-general; no dependencies beyond the stdlib)
import json, itertools, os, sys, random
from collections import Counter
PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
E = {x['name']: x for x in json.load(open(os.path.join(PKG, 'data/examples.json')))}

def orient(F):
    """coherent orientation of a strongly connected pseudomanifold given by its facets (sorted tuples)"""
    F = [tuple(f) for f in F]; n = len(F[0]); rid = {}
    for f in F:
        for i in range(n): rid.setdefault(f[:i] + f[i+1:], []).append((f, i))
    assert all(len(v) == 2 for v in rid.values()), 'not a pseudomanifold'
    eps = {F[0]: 1}; st = [F[0]]
    while st:
        f = st.pop()
        for i in range(n):
            for g, j in rid[f[:i] + f[i+1:]]:
                if g == f: continue
                e = -eps[f] * (-1) ** (i + j)
                if g in eps: assert eps[g] == e, 'not orientable'
                else: eps[g] = e; st.append(g)
    assert len(eps) == len(F), 'not strongly connected'
    return eps

def psign(s):
    r = 1
    for i in range(len(s)):
        for j in range(i + 1, len(s)):
            if s[i] > s[j]: r = -r
    return r

def contributions(F, eps, col, C):
    """per facet: (target m, signed contribution to deg_m), with the boundary orientation (-1)^m of the target facet;
    0 for degenerate facets.  C = number of colours = dim + 2."""
    out = {}
    for f in F:
        cs = [col[v] for v in f]
        if len(set(cs)) < len(f): out[f] = (None, 0); continue
        m = next(x for x in range(C) if x not in cs)
        out[f] = (m, (-1) ** m * eps[f] * psign(cs))
    return out

def degrees(F, eps, col, C):
    c = contributions(F, eps, col, C)
    return [sum(v for (m, v) in c.values() if m == t) for t in range(C)]

def connected(S):
    adj = {}
    for e in S:
        for a in e: adj.setdefault(a, set()).update(x for x in e if x != a)
    seen = {next(iter(adj))}; st = list(seen)
    while st:
        a = st.pop()
        for b in adj[a]:
            if b not in seen: seen.add(b); st.append(b)
    return len(seen) == len(adj)

def euler(S):
    faces = set()
    for s in S:
        for k in range(1, len(s) + 1): faces.update(itertools.combinations(s, k))
    return sum((-1) ** (len(c) - 1) for c in faces)

def is_sphere(S):
    """recursive check: Euler characteristic of a sphere and every vertex link a sphere, down to circles"""
    d = len(S[0]) - 1
    if d == 1:
        return all(v == 2 for v in Counter(x for e in S for x in e).values()) and connected(S)
    if euler(S) != 1 + (-1) ** d: return False
    return all(is_sphere([tuple(x for x in s if x != v) for s in S if v in s]) for v in {x for s in S for x in s})

def subdivide(F, col, f, C):
    """stellar subdivision of facet f; the new vertex gets the colour missing from f"""
    v = len(col); miss = next(x for x in range(C) if x not in [col[u] for u in f])
    return [g for g in F if g != f] + [tuple(sorted([x for x in f if x != y] + [v])) for y in f], col + [miss]

ok = True
def check(cond, msg):
    global ok
    if not cond: ok = False; print('FAIL:', msg)

print('(A) suspension construction')
for name, label in [('nonpolytopal_nd_seed107236_V10', 'S_1'), ('nonpolytopal_nd_seed107427_V10', 'S_2'), ('nonpolytopal_nd_seed101272_V10', 'S_3')]:
    K = E[name]; F = [tuple(f) for f in K['facets']]; col = list(K['colouring']); V = K['V']
    d = abs(degrees(F, orient(F), col, 5)[0])
    a, b = V, V + 1
    SF = [tuple(sorted(f + (a,))) for f in F] + [tuple(sorted(f + (b,))) for f in F]; scol = col + [5, 5]
    eps = orient(SF); con = contributions(SF, eps, scol, 6); deg = degrees(SF, eps, scol, 6)
    check(is_sphere(SF), f'{label}: suspension not a sphere')
    check(all(len({scol[v] for v in f}) == 5 for f in SF), f'{label}: suspension map not injective on a facet')
    check(all(con[tuple(sorted(f + (a,)))][1] == -con[tuple(sorted(f + (b,)))][1] != 0 for f in F), f'{label}: cone pair signs')
    check(deg == [0] * 6, f'{label}: suspension degree {deg}')
    neg = [f for f in SF if con[f][1] < 0]
    check(len(neg) == len(F), f'{label}: {len(neg)} negative facets, expected {len(F)}')
    rng = random.Random(2026)
    for k in range(1, len(F) + 1):
        for choice in [neg[:k], rng.sample(neg, k), rng.sample(neg, k)]:   # first k, and two random k-subsets
            G, gc = SF, scol
            for f in choice: G, gc = subdivide(G, gc, f, 6)
            eG = orient(G)
            # signed degree (added in v4): orient G to agree with the suspension's orientation on a surviving facet
            f0 = next(f for f in SF if f not in choice); s = eps[f0] * eG[f0]; eG = {f: s * e for f, e in eG.items()}
            dg = degrees(G, eG, gc, 6)
            good = dg == [k] * 6 and len(gc) == 12 + k and all(len({gc[v] for v in f}) == 5 for f in G) and is_sphere(G)
            check(good, f'{label}: k={k} choice {sorted(choice)[:2]}... signed degrees {dg}')
    print(f'  {label} ({name}): d={d}, f_3={len(F)}; suspension: 12 vertices, 60 facets, injective, degree 0, {len(neg)} negative facets;'
          f' subdividing k negative facets (first k, and two random k-subsets) gives a complex passing the manifold/Euler checks'
          f' with an injective-on-facets map of signed degree +k on all six targets (orientation inherited from the suspension)'
          f' and 12+k vertices, for every k=1..{len(F)}: OK')

print('(C) K_7 from K_5 (added in v4, observation of Q. Wang): subdivide the two minority facets of K_5')
K = E['census10_57765']; F = [tuple(f) for f in K['facets']]; col = list(K['colouring'])
eps = orient(F); con = contributions(F, eps, col, 5); d5 = degrees(F, eps, col, 5)[0]
eps = {f: e * (1 if d5 > 0 else -1) for f, e in eps.items()}; con = contributions(F, eps, col, 5)
neg = sorted(f for f in F if con[f][1] < 0)
check(neg == [(0, 2, 3, 4), (1, 2, 3, 4)], f'K_5 minority facets {neg}')
G, gc = F, col
for f in neg: G, gc = subdivide(G, gc, f, 5)          # new vertices a = 10 (in 0234), b = 11 (in 1234)
mp = [2, 1, 10, 8, 9, 6, 4, 5, 3, 7, 0, 11]          # Wang: (0,1,2,3,4,5,6,7,8,9,a,b) -> (2,1,a,8,9,6,4,5,3,7,0,b)
K7 = E['v12_degree7']; F7 = {tuple(sorted(f)) for f in K7['facets']}; c7 = K7['colouring']
img = {tuple(sorted(mp[v] for v in f)) for f in G}
perm = {}
for v in range(12): perm.setdefault(gc[v], set()).add(c7[mp[v]])
colperm_ok = all(len(s) == 1 for s in perm.values())
P = {k: next(iter(s)) for k, s in perm.items()} if colperm_ok else {}
dG = degrees(G, orient(G), gc, 5)
check(img == F7, 'K_5 subdivided at 0234, 1234 is not isomorphic to K_7 under the stated relabelling')
check(colperm_ok and sorted(P.values()) == list(range(5)), 'colourings do not correspond under a colour permutation')
check(len(G) == 35 and len(set(dG)) == 1 and abs(dG[0]) == 7, f'subdivided K_5: {len(G)} facets, degrees {dG}')
print(f'  minority facets of K_5 (degree +5): {neg}; after subdividing both: 12 vertices, {len(G)} facets, |degree| {abs(dG[0])};'
      f' the relabelling (0..9,a,b) -> {mp} maps it onto K_7, facets {"equal" if img == F7 else "DIFFERENT"},'
      f' colour permutation {dict(sorted(P.items()))}: OK')

print('(B) uniqueness of the proper 5-colourings of K_6 and K_5')
for name, label in [('census10_128691', 'K_6'), ('census10_57765', 'K_5')]:
    K = E[name]; F = [tuple(f) for f in K['facets']]; V = 10
    edges = {e for f in F for e in itertools.combinations(f, 2)}
    non = [e for e in itertools.combinations(range(V), 2) if e not in edges]
    adj = {v: set() for v in range(V)}
    for u, w in non: adj[u].add(w); adj[w].add(u)
    triangle = any(x in adj[w] for u in range(V) for w in adj[u] for x in adj[u] if w < x)
    def pm(rem):
        if not rem: return 1
        u = min(rem); return sum(pm(rem - {u, w}) for w in adj[u] if w in rem)
    npm = pm(frozenset(range(V)))
    cols = []
    def rec(i, c):
        if i == V: cols.append(tuple(c)); return
        for k in range(5):
            if all(not (c[j] == k and (j, i) in edges) for j in range(i)):
                c.append(k); rec(i + 1, c); c.pop()
    rec(0, [])
    partitions = {frozenset(frozenset(i for i in range(V) if c[i] == k) for k in range(5)) for c in cols}
    stored = frozenset(frozenset(i for i in range(V) if K['colouring'][i] == k) for k in range(5))
    check(not triangle and npm == 1, f'{label}: non-edge graph not (triangle-free with a unique perfect matching)')
    check(len(cols) == 120 and len(partitions) == 1 and stored in partitions, f'{label}: {len(cols)} colourings, {len(partitions)} partitions')
    print(f'  {label} ({name}): non-edges {non}; triangle-free: {not triangle}; perfect matchings: {npm};'
          f' proper 5-colourings: {len(cols)}, distinct partitions into colour classes: {len(partitions)} (= the stored colouring): OK')
print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED'); sys.exit(0 if ok else 1)
