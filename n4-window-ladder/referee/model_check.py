# Solver-free check of a SAT witness: given chi on all sorted 4-sets (dict quad -> +-1), verify every relation of the window
# system directly from the definition and recompute the column gains. Uses no CNF and no encoder code except the point layout.
import itertools

def sgn(t):
    return 1 if sum(1 for i in range(4) for j in range(i + 1, 4) if t[i] > t[j]) % 2 == 0 else -1

def chi(m, t): return sgn(t) * m[tuple(sorted(t))]

def check(m, K, R=6):
    C = [R + 2 + i for i in range(K + 1)]; bad = 0; nrel = 0
    for i in range(K):
        c, d = C[i], C[i + 1]
        sets = set(tuple(sorted(S)) for S in itertools.combinations(list(range(R + 1)) + [c, d], 6))
        sets |= {tuple(sorted((0, 1, R, R + 1, c, d))), tuple(sorted((0, R - 1, R, R + 1, c, d)))}
        for S in sets:
            for s, t in itertools.combinations(S, 2):
                a, b, cc, dd = [p for p in S if p not in (s, t)]
                P1 = chi(m, (s, t, a, b)) * chi(m, (s, t, cc, dd)); P2 = -chi(m, (s, t, a, cc)) * chi(m, (s, t, b, dd))
                P3 = chi(m, (s, t, a, dd)) * chi(m, (s, t, b, cc)); nrel += 1
                if P1 == P2 == P3: bad += 1
    gains = []
    for i in range(K):
        g = 0
        for r in range(1, R + 1):
            cell = (r, r + 1, C[i], C[i + 1]); v = chi(m, cell)
            reps = [chi(m, tuple(0 if j == k else cell[j] for j in range(4))) for k in range(4)]
            if all(x == -v for x in reps): g += v
        gains.append(g)
    return bad, nrel, gains
