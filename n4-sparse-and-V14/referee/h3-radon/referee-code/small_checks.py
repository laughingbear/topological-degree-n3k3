# small independent checks: (a) number of dihedral classes of h-sets (orbit enumeration, no canonical form);
# (b) T2: number of defect tables for d = 2 up to renaming; (c) the d = 1 tables of section 2.
import itertools, collections
def nclasses(V, h):
    seen = set(); n = 0
    for U in itertools.combinations(range(V), h):
        if U in seen: continue
        n += 1
        for r in range(V):
            for s in (1, -1): seen.add(tuple(sorted((s * u + r) % V for u in U)))
    return n
print('(a) classes:', {(V, h): nclasses(V, h) for V, h in [(12, 2), (12, 3), (12, 4), (13, 3), (13, 4), (13, 5), (14, 2), (14, 3), (14, 4), (14, 5), (16, 2), (16, 3)]})
def tables(d, hmax_f):
    out = collections.Counter(); S3 = list(itertools.permutations(range(3)))
    for f in itertools.product(range(hmax_f + 1), repeat=3):
        for p in itertools.product(range(d + 1), repeat=3):
            if any(d - p[u] - f[w] < 0 for u in range(3) for w in range(3) if u != w): continue
            wxyz = 2 * d - sum(p) - sum(f)
            if abs(wxyz) > 1: continue
            key = min(tuple((p[s[i]], f[s[i]]) for i in range(3)) for s in S3); out[(key, wxyz)] = 1
    return out
t = tables(2, 1); print('(b) d = 2 tables up to renaming:', len(t), 'by w_xyz:', dict(collections.Counter(w for _, w in t)))
t = tables(1, 0); print('(c) d = 1 tables (f = 0) with |w_xyz| <= 1 up to renaming [(p_u, f_u)]:', sorted(t))
