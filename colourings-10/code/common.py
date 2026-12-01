"""Shared helpers.  A colouring col (list, colours 0..4) of an oriented simplicial 3-sphere (facets = sorted 4-tuples)
is a simplicial map to the boundary of the 4-simplex.  Degree convention: for the target facet T_m = {0..4} minus {m},
deg_m = (-1)^m * sum over facets F coloured exactly T_m of eps_F * sign(colours of F read in increasing vertex order).
All five deg_m are equal for a genuine simplicial map of spheres (checked everywhere)."""
import itertools
def orient(F):
    F = [tuple(f) for f in F]; tri = {}
    for f in F:
        for i in range(4): tri.setdefault(f[:i] + f[i+1:], []).append((f, i))
    assert all(len(v) == 2 for v in tri.values()), 'not a pseudomanifold'
    eps = {F[0]: 1}; st = [F[0]]
    while st:
        f = st.pop()
        for i in range(4):
            for g, j in tri[f[:i] + f[i+1:]]:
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
def signed(F, eps, col):
    """per-facet contribution, normalised so that it is comparable across targets"""
    out = {}
    for f in F:
        cs = [col[v] for v in f]
        if len(set(cs)) < 4: out[f] = 0; continue
        m = next(x for x in range(5) if x not in cs); out[f] = (-1) ** m * eps[f] * psign(cs)
    return out
def degrees(F, eps, col):
    s = signed(F, eps, col)
    return [sum(v for f, v in s.items() if all(col[x] != m for x in f)) for m in range(5)]
def links_ok(F, V):
    for v in range(V):
        lk = [tuple(x for x in f if x != v) for f in F if v in f]
        E = {e for t in lk for e in itertools.combinations(t, 2)}; Vs = {x for t in lk for x in t}
        if len(Vs) - len(E) + len(lk) != 2: return False
    return True
def subdivide(F, col, f):
    """stellar subdivision of facet f; the new vertex gets the colour missing from f"""
    v = len(col); miss = next(x for x in range(5) if x not in [col[u] for u in f])
    return [g for g in F if g != f] + [tuple(sorted([x for x in f if x != y] + [v])) for y in f], col + [miss]
def plus_one(F, col):
    """raise |deg| by one with facet subdivisions only: Wang's move (subdivide a minority facet, +1 vertex) if possible,
    else Ryabichev's A(K) (subdivide a majority facet, then two of its four new minority facets; +3 vertices)"""
    eps = orient(F); per = degrees(F, eps, col); d = per[0]; assert len(set(per)) == 1
    sg = 1 if d >= 0 else -1; s = signed(F, eps, col)
    neg = [f for f in F if s[f] == -sg]
    if neg: return subdivide(F, col, neg[0]) + ('Wang move (+1 vertex)',)
    pos = [f for f in F if s[f] == sg]
    F1, c1 = subdivide(F, col, pos[0]); e1 = orient(F1); s1 = signed(F1, e1, c1); d1 = degrees(F1, e1, c1)[0]
    sg1 = 1 if d1 >= 0 else -1
    new = [g for g in F1 if len(c1) - 1 in g and s1[g] == -sg1]
    F2, c2 = subdivide(F1, c1, new[0]); F3, c3 = subdivide(F2, c2, new[1])
    return F3, c3, 'Ryabichev A(K) (+3 vertices)'
def write_txt(L, path):
    """format read by census.c: count, then per sphere: #facets, then a b c d eps per facet"""
    with open(path, 'w') as out:
        out.write(f'{len(L)}\n')
        for F in L:
            F = [tuple(sorted(f)) for f in F]; eps = orient(F)
            out.write(str(len(F)) + ' ' + ' '.join(f'{a} {b} {c} {d} {eps[(a,b,c,d)]}' for a, b, c, d in F) + '\n')
