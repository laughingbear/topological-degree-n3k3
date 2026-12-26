# B384: section 3. Rule R1 (three identities and signs, fractions) and Theorem 2 (counting), T3 coordinates.
import sys, itertools, time
from fractions import Fraction as F
from z3 import Real, Solver, Sum, sat, unsat, Bool, Optimize, Or, Not, If, is_true

def rays(m, M):
    q = 4*(M + m)
    A = lambda i: (F(0), F(0), F(1), F(q)**(2*i))
    B = lambda j: (F(1), F(-(M + j)), F(0), F(q)**(2*j - 1))
    C = lambda k: (F(1), F(M + k), F(q)**(2*k), F(0))
    return q, A, B, C

def members(m):
    # pairs (i, k): A_i B_(i+k) C_k, i even, 1 <= k <= m, 1 <= i + k <= m
    return [(i, k) for i in range(-(m-1), m) if i % 2 == 0 for k in range(1, m+1) if 1 <= i + k <= m]

def comb(*terms):
    return tuple(sum(c*v[x] for c, v in terms) for x in range(4))

def r1_triples(m):
    S = set(members(m)); out = []
    for (i, k1) in S:
        for (i2, k2) in S:
            if i2 != i or k2 <= k1: continue
            for (ip, k) in S:
                if ip < i and k1 < k < k2: out.append(((i, k1), (i, k2), (ip, k)))
    return out

def check_r1(m, M):
    q, A, B, C = rays(m, M)
    n = 0
    for (P, Q, T) in r1_triples(m):
        (i, k1), (_, k2), (ip, k) = P, Q, T
        j1, j2 = i + k1, i + k2
        rho = F(q)**(2*(ip - i))
        b2 = F(2*M + k2 + j1, j2 - j1); b1 = 1 + b2
        a = (F(q)**(2*j2)*(1 - b2/q) + b1*F(q)**(2*j1 - 1)) / (F(q)**(2*i) - F(q)**(2*ip))
        x = F(q)**(2*k2) - a
        g = F(k2 - k1, k - k1); c = F(k2 - k, k - k1)
        al = (F(q)**(2*k2) - a*(1 - rho) - g*F(q)**(2*k) + c*F(q)**(2*k1)) / (1 - rho)
        xp = (al + a)*rho
        phi1 = comb((1, C(k2)), (-a, A(ip)))                              # cone Q - cone T
        phi2 = comb((x, A(i)), (b1, B(j1)), (-b2, B(j2)))                 # cone P - cone Q (A_i shared)
        phi3 = comb((al, A(ip)), (g, C(k)), (-xp, A(i)), (-c, C(k1)))     # cone T - cone P
        assert phi1 == phi2 == phi3, (m, M, P, Q, T)
        assert a > 0 and b1 > 0 and b2 > 0 and g > 0 and c > 0 and al > 0 and xp > 0, (m, M, P, Q, T)
        assert b2 > 1 and 4*b2 <= q
        # the corners used really belong to the right members and are not shared wrongly
        cP = {('A', i), ('B', j1), ('C', k1)}; cQ = {('A', i), ('B', j2), ('C', k2)}; cT = {('A', ip), ('B', ip + k), ('C', k)}
        assert ('C', k2) in cQ - cT and ('A', ip) in cT - cQ
        assert ('B', j1) in cP - cQ and ('B', j2) in cQ - cP and ('A', i) in cP & cQ
        assert {('A', ip), ('C', k)} <= cT - cP and {('A', i), ('C', k1)} <= cP - cT
        assert not (cP & cQ & cT)
        n += 1
    return n

def no_heights(vecs_of_tris):
    """cone version of the definition: linear y_j on R^4, y_j = h on corners of t_j, y_j < h on other corners. True iff NO heights."""
    V = []
    for t in vecs_of_tris:
        for x in t:
            if x not in V: V.append(x)
    s = Solver()
    H = {x: Real(f'h{n}') for n, x in enumerate(V)}
    for j, t in enumerate(vecs_of_tris):
        y = [Real(f'y{j}_{c}') for c in range(4)]
        for x in V:
            e = Sum([y[c]*x[c] for c in range(4)])
            s.add(e == H[x] if x in t else e < H[x])
    return s.check() == unsat

def bad_triples(m, M):
    q, A, B, C = rays(m, M)
    mem = members(m)
    vec = {(i, k): (A(i), B(i + k), C(k)) for (i, k) in mem}
    bad = []
    for tr in itertools.combinations(mem, 3):
        if no_heights([vec[t] for t in tr]): bad.append(tr)
    return mem, bad

def max_free(mem, triples):
    o = Optimize()
    X = {t: Bool(f'x_{n}') for n, t in enumerate(mem)}
    for tr in triples: o.add(Or([Not(X[t]) for t in tr]))
    o.maximize(Sum([If(X[t], 1, 0) for t in mem]))
    assert o.check() == sat
    mo = o.model()
    return sum(1 for t in mem if is_true(mo.eval(X[t], model_completion=True)))

if __name__ == '__main__':
    what = sys.argv[1]
    if what == 'ident':
        for (m, M) in [(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(5,1),(6,4),(7,2),(8,5),(9,7),(10,3),(14,3),(15,1),(16,0)]:
            print('m', m, 'M', M, 'members', len(members(m)), 'R1 triples', check_r1(m, M), ': three identities and all signs hold (fractions)', flush=True)
    if what == 'bad':
        for arg in sys.argv[2:]:
            m, M = map(int, arg.split(','))
            t0 = time.time()
            mem, bad = bad_triples(m, M)
            badset = set(frozenset(t) for t in bad)
            r1 = set(frozenset(t) for t in r1_triples(m))
            cols = sorted(set(i for i, k in mem))
            print(f'm {m} M {M}: members {len(mem)}, columns {len(cols)} (sizes {[sum(1 for t in mem if t[0]==i) for i in cols]}), '
                  f'bad triples {len(badset)}, R1 triples {len(r1)}, R1 inside bad: {r1 <= badset}, '
                  f'largest set without bad triple {max_free(mem, bad)}, largest set without R1 triple {max_free(mem, [tuple(t) for t in r1])}, '
                  f'3m-4 = {3*m-4}, seconds {time.time()-t0:.0f}', flush=True)
    if what == 'count':
        # the counting argument, checked on its own: for every R1-free set S, (number of non-end members) <= m-2 etc.
        import random
        for m in range(4, 13):
            mem = members(m); r1 = r1_triples(m)
            cols = sorted(set(i for i, k in mem))
            ones = sum(1 for i in cols if sum(1 for t in mem if t[0] == i) == 1)
            ends_bound = sum(min(2, sum(1 for t in mem if t[0] == i)) for i in cols)
            # rows 1 and m: every member there is the lowest / highest of its whole column
            ok_rows = all(k == min(kk for ii, kk in mem if ii == i) for (i, k) in mem if k == 1) and \
                      all(k == max(kk for ii, kk in mem if ii == i) for (i, k) in mem if k == m)
            print(f'm {m}: columns {len(cols)}, columns with one member {ones}, end members at most {ends_bound}, '
                  f'(m-2) + that = {m-2+ends_bound}, 3m-4 = {3*m-4}, rows 1 and m only end members: {ok_rows}, '
                  f'largest R1-free set {max_free(mem, r1) if m <= 10 else "not run"}', flush=True)
