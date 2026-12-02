"""Referee: (1) the row-permutation identities of 'Signs of the windows' and of tau'_3 = -sigma_2, checked numerically on
random maps; (2) V = 7: search for a lifted map with half-space set U = {0,1,3,5} (shape {-2,0,1,3}) and |deg| = 3 = 4b-5
(the theorem is claimed only for V >= 9; if such a map exists the restriction is necessary); (3) even V = 10: the (a)
bound S <= 4b-3 on random/climbed general maps (and whether 4b-4 is exceeded)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref import Map, random_map, random_lifted, det, sgn
from refG_real import window_lambdas, pieces


def identities(M):
    s = M.sign; V = M.V
    rho3 = s(1, 2, 3, 4); tp4 = s(0, 1, 4, 2); sig2 = s(0, 1, 2, 3); sig3 = s(0, 1, 3, 4)
    W1 = window_lambdas(M, [0, 1, 2, 3, 4])
    ok = W1 == [rho3, -s(2, 3, 0, 4), sig3, tp4, sig2] and s(2, 3, 1, 4) == rho3 and s(2, 3, 0, 4) == s(0, 2, 3, 4)
    sm2 = s(0, 1, -2, -1); sm3 = s(0, 1, -3, -2); tm3 = s(-1, 0, -3, 1); pm3 = s(-1, 0, -3, -2)
    W2 = window_lambdas(M, [-3, -2, -1, 0, 1])
    ok &= W2 == [sm2, -tm3, sm3, s(-3, -2, 1, -1), pm3] and pm3 == -s(-3, -2, 0, -1) and tm3 == s(-3, -1, 0, 1)
    ok &= s(0, 1, 3, 2) == -sig2   # tau'_3 = -sigma_2
    return ok

if __name__ == '__main__':
    rng = random.Random(3)
    n = 0
    for V in (9, 11, 13):
        for _ in range(30):
            assert identities(random_map(V, rng)); n += 1
    print(f'window / row-permutation identities: OK on {n} random maps')
    # V = 7 attack
    V = 7; U = [0, 1, 3, 5]; best = 0; bestmap = None
    for seed in range(6):
        r = random.Random(seed)
        P = [tuple(r.randint(-30, 30) for _ in range(3)) for _ in range(V)]
        def mk(P): return [tuple(-v for v in (*p, 1)) if k in U else (*p, 1) for k, p in enumerate(P)]
        def val(P):
            try: M = Map(mk(P))
            except ValueError: return None
            return abs(M.deg(r))
        cur = val(P)
        while cur is None:
            P = [tuple(r.randint(-30, 30) for _ in range(3)) for _ in range(V)]; cur = val(P)
        for it in range(1500):
            Q = list(P); k = r.randrange(V); Q[k] = tuple(c + r.randint(-10, 10) for c in Q[k])
            v = val(Q)
            if v is not None and v >= cur:
                P, cur = Q, v
        if cur > best: best, bestmap = cur, mk(P)
    M = Map(bestmap)
    from ref import halfspace_sets
    print(f'V=7 lifted maps with U={U} negated (U a half-space set): max |deg| found = {best} (4b-6 = 2, 4b-5 = 3, D(7) = 3); '
          f'U is a half-space set: {frozenset(U) in halfspace_sets(M)}; witness map {bestmap}')
    # even V = 10: S on general maps vs 4b-3
    V = 10; b = (V - 3) // 2; U = [0, 1, 3, 8]; mx = 0
    for seed in range(4):
        r = random.Random(100 + seed)
        M = random_map(V, r); P = list(M.C); cur = M.S(U, r)
        for it in range(800):
            Q = list(P); k = r.randrange(V); Q[k] = tuple(c + r.randint(-15, 15) for c in Q[k])
            try: M2 = Map(Q)
            except ValueError: continue
            v = M2.S(U, r)
            if v >= cur: P, cur = Q, v
        mx = max(mx, cur)
    print(f'V=10 (even, b={b}): max S found on climbed general maps = {mx}; part (a) bound 4b-3 = {4*b-3}; odd-V value 4b-5 = {4*b-5}')
