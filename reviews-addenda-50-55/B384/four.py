# B384: section 2, the four triangles. Everything with fractions; z3 only proposes, fractions check.
import itertools
from lib import *

T = [((2,1,0),(-4,2,0),(2,4,-1)), ((3,-3,0),(3,-4,0),(-4,1,-3)), ((-3,-3,-3),(3,-2,4),(1,-3,0)), ((-3,4,-3),(-1,3,-2),(-2,-3,2))]
print('12 different corners:', len(corners_of(T)) == 12, '; non-degenerate:', all(nondeg(t) for t in T))
print('pairwise disjoint (exact LP, no common point):', all(proper_pair(a, b) for a, b in itertools.combinations(T, 2)))

# second, independent disjointness test without LP: two triangles meet iff an edge of one meets the other triangle.
def seg_tri(p, q, t):
    # does the closed segment pq meet the closed triangle t ?  exact
    u, v = sub(t[1], t[0]), sub(t[2], t[0]); n = cross(u, v)
    dp, dq = dot(n, sub(p, t[0])), dot(n, sub(q, t[0]))
    if dp == 0 and dq == 0:
        # coplanar: segment meets triangle iff an end is inside or it crosses an edge (2D); do it by brute force on the line parameter
        if in_tri(p, t) or in_tri(q, t): return True
        d = sub(q, p)
        for a, b in ((0, 1), (1, 2), (2, 0)):
            e = sub(t[b], t[a]); w = sub(t[a], p)
            c = cross(d, e)
            if any(x != 0 for x in c):
                k = [i for i in range(3) if c[i] != 0][0]
                s = F(cross(w, e)[k], c[k]); r = F(cross(w, d)[k], c[k])
                if 0 <= s <= 1 and 0 <= r <= 1: return True
        return False
    if dp * dq > 0: return False
    s = F(dp, dp - dq)
    x = tuple(p[i] + s * (q[i] - p[i]) for i in range(3))
    return in_tri(x, t)
def meet(t, tp):
    E = lambda t: ((t[0], t[1]), (t[1], t[2]), (t[2], t[0]))
    return any(seg_tri(p, q, tp) for p, q in E(t)) or any(seg_tri(p, q, t) for p, q in E(tp))
print('pairwise disjoint (edge-against-triangle test):', not any(meet(a, b) for a, b in itertools.combinations(T, 2)))

# every three have common heights (certificate checked in fractions inside heights())
for tr in itertools.combinations(range(4), 3):
    ok, cert = heights([T[i] for i in tr])
    print('triple', tr, 'common heights:', ok)
    c3 = any_cycle3([T[i] for i in tr])[0]
    on = any(cycle([T[i] for i in tr], o, 'fin', off=False)[0] for o in ((0,1,2),(0,2,1)))
    print('   direct search for a viewpoint seeing a 3-cycle (finite off the triangles / at infinity):', c3, '; viewpoint on a triangle:', on)

# all four: no common heights
ok, cert = heights(T)
print('all four common heights (z3):', ok)

# certificate for "no": a balanced system of views, found by z3, checked here in fractions
s = Solver()
pairs = list(itertools.combinations(range(4), 2))
al = {p: [Real(f'al{p[0]}{p[1]}_{k}') for k in range(3)] for p in pairs}   # on corners of t_j
be = {p: [Real(f'be{p[0]}{p[1]}_{k}') for k in range(3)] for p in pairs}   # on corners of t_i
def hat(x): return (1,) + tuple(x)
def phi_expr(p, A, B):
    i, j = p
    return [sum(A[k]*hat(T[j][k])[c] for k in range(3)) - sum(B[k]*hat(T[i][k])[c] for k in range(3)) for c in range(4)]
PH = {p: phi_expr(p, al[p], be[p]) for p in pairs}
for p in pairs: s.add([x >= 0 for x in al[p] + be[p]])
for j in range(4):
    for c in range(4):
        s.add(Sum([PH[(i, j)][c] for i in range(j)]) - Sum([PH[(j, i)][c] for i in range(j+1, 4)]) == 0)
s.add(Sum([x for p in pairs for x in al[p] + be[p]]) == 1)
r = s.check(); print('balanced system of views exists (z3):', r)
m = s.model()
alv = {p: [mval(m, x) for x in al[p]] for p in pairs}; bev = {p: [mval(m, x) for x in be[p]] for p in pairs}
PHv = {p: phi_expr(p, alv[p], bev[p]) for p in pairs}
assert all(x >= 0 for p in pairs for x in alv[p] + bev[p]) and sum(x for p in pairs for x in alv[p] + bev[p]) == 1
for j in range(4):
    for c in range(4):
        assert sum(PHv[(i, j)][c] for i in range(j)) - sum(PHv[(j, i)][c] for i in range(j+1, 4)) == 0
print('  checked in fractions: phi_ij in cone t_j - cone t_i, balance at every j, total weight 1. So NO common heights (PROVED by this certificate).')
for p in pairs: print('  phi', p, '=', [str(x) for x in PHv[p]], ' weights on t_j', [str(x) for x in alv[p]], ' on t_i', [str(x) for x in bev[p]])
nz = [p for p in pairs if any(x != 0 for x in PHv[p])]
print('  pairs with phi not 0:', nz)

# no 4-cycle: (i) certificate: affine y_1..y_4 compatible along the closed chain  => no viewpoint at all sees that chain as a cycle
for order in ((0,1,2,3), (0,1,3,2), (0,2,1,3)):
    cons = [(order[e], order[(e+1) % 4]) for e in range(4)]
    ok, Yv = heights(T, consecutive_only=cons)
    print('closed chain', order, ': four affine functions compatible along the chain (checked in fractions):', ok)
# (ii) direct search, both directions, finite viewpoints off the triangles, viewpoints on a triangle, viewpoints at infinity
res = []
for order in itertools.permutations(range(4)):
    if order[0] != 0: continue
    res.append((order, cycle(T, order, 'fin')[0], cycle(T, order, 'fin', off=False)[0], cycle(T, order, 'inf')[0]))
print('direct search for 4-cycles (order, finite off, on a triangle, at infinity):', res)
