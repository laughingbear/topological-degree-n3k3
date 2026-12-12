"""P362 library-free exact check of the FORMULA certificate for Z_k (no LP).  Usage: check_zk_formula.py k1 k2
Z_k (P361): g_l = (-1)^l (1 - t^2, 2t, 1 + t^2), t = p(l) + 1, p(l) = l+1 (l even), l-1 (l odd); integer vectors.
Certificate (all weights 1, H-facets only):
  block quadrilaterals  Q(s,t) = pairs (2s-1,2t), (2s,2t), (2s,2t+1), (2s-1,2t+1)  on the face T = {2s-2,2s-1,2s} u {2t-1,2t,2t+1},  1 <= s, t >= s+2;
  window relations      W(s)   = pairs (2s-1,2s+1), (2s-1,2s+2), (2s-1,2s+3), (2s,2s+3)  on the window T = {2s-2,...,2s+3},  s = 1..k-1;
  residual              the single pair (2k-1, 2k+1).
Checks, exactly (integer determinants): genericity; every listed pair crosses; the listed sets are pairwise disjoint and together with the residual
pair they are exactly the crossing pairs; for every relation, its four H-facets lie on the facet cycle of its face (cycle = pairs {u,v} in T with
T \ {u,v} crossing, linked by shared labels) in the listed cyclic order (up to rotation/reflection), and iota = -sign det(g_i, g_{j-1}, g_j)
alternates along it.  Then sum_H iota eta <= 2 * #relations + 1 = k^2 - k + 1 for every colouring with <= 2 changes around these cycles."""
import sys, itertools
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def crosses(g, Q):
    a, b, c, d = (g[x] for x in Q); s = [det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c)]
    return all(x > 0 for x in s) or all(x < 0 for x in s)
for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    N = 2 * k + 2; n = N - 1
    p = [l + 1 if l % 2 == 0 else l - 1 for l in range(N)]
    g = [tuple((-1) ** l * x for x in (1 - (p[l] + 1) ** 2, 2 * (p[l] + 1), 1 + (p[l] + 1) ** 2)) for l in range(N)]
    ok = {'generic': all(det3(g[a], g[b], g[c]) != 0 for a, b, c in itertools.combinations(range(N), 3))}
    cross = {(i, j) for i in range(1, n + 1) for j in range(i + 2, n + 1) if crosses(g, (i - 1, i, j - 1, j))}
    iota = {(i, j): (-1 if det3(g[i], g[j - 1], g[j]) > 0 else 1) for (i, j) in cross}
    rels = []
    for s in range(1, k + 1):
        for t in range(s + 2, k + 1):
            rels.append(((2*s-2, 2*s-1, 2*s, 2*t-1, 2*t, 2*t+1), [(2*s-1, 2*t), (2*s, 2*t), (2*s, 2*t+1), (2*s-1, 2*t+1)]))
    for s in range(1, k):
        rels.append((tuple(range(2*s-2, 2*s+4)), [(2*s-1, 2*s+1), (2*s-1, 2*s+2), (2*s-1, 2*s+3), (2*s, 2*s+3)]))
    used = [pr for _, q in rels for pr in q]; resid = (2*k-1, 2*k+1)
    ok['all listed pairs cross'] = all(pr in cross for pr in used) and resid in cross
    ok['disjoint and exhaustive'] = len(used) == len(set(used)) and set(used) | {resid} == cross and resid not in used
    good = True
    for T, q in rels:
        edges = [(u, v) for u, v in itertools.combinations(T, 2) if crosses(g, tuple(x for x in T if x not in (u, v)))]
        adj = {}
        for u, v in edges: adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        if any(len(x) != 2 for x in adj.values()): good = False; break
        cyc = [min(adj)]; prev = None
        while True:
            nxt = [w for w in adj[cyc[-1]] if w != prev][0]
            if nxt == cyc[0]: break
            prev = cyc[-1]; cyc.append(nxt)
        m = len(cyc); facets = [frozenset(x for x in T if x not in (cyc[t], cyc[(t + 1) % m])) for t in range(m)]
        pos = []
        for (i, j) in q:
            S = frozenset((i - 1, i, j - 1, j))
            if S not in facets: good = False; break
            pos.append(facets.index(S))
        if not good: break
        if not any(sum(seq[a] > seq[(a + 1) % 4] for a in range(4)) == 1 for seq in (pos, pos[::-1])): good = False; break
        sg = [iota[pr] for pr in q]
        if not all(sg[a] == -sg[a + 1] for a in range(3)): good = False; break
    ok['relations on their cycles, cyclic order, iota alternating'] = good
    bound = 2 * len(rels) + 1
    print(f'k {k} V {N+1} U {len(cross)} relations {len(rels)} bound {bound} (k^2-k+1 = {k*k-k+1}, k^2 = {k*k})  all checks: {all(ok.values())}', {kk: v for kk, v in ok.items() if not v} or '', flush=True)
