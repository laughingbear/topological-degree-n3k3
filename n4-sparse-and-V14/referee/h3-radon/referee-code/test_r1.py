# R1 soundness tests (referee).  Usage: python3 test_r1.py <authors' code dir> [seed]
#  A. rad.py's fan (through its own clauses) vs my sign fan vs my geometric fan vs exact link degree at a generic u,
#     for all u, both sides, all twists N of a neighbourhood set (u+-1, u+-2, u+3, one random) -> includes test vertex
#     in N, apex in N, slot vertices in N.
#  B. sum over every ordering of U (|U| <= 4, incl. adjacent U) of exact link degrees = -deg L^(U); deg L = 0.
#  C. every (R) and GP clause of rad.py satisfied by real chirotopes; clause counts; random/perturbed sign vectors rejected.
#  D. mirror image, rotation and reflection of the cycle.
#  E. brute force: rad.py's GP clauses on a 6-set forbid exactly the sign patterns violating some 3-term relation.
import sys, itertools, random, collections
sys.path.insert(0, sys.argv[1])
import rad
from pysat.solvers import Glucose4
from myref import *
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
st = collections.Counter()

def units(E, chi): return [E.var[S] * chi[S] for S in chi]

# ---------- A
for V in (7, 8, 9, 10, 11, 12):
    F = facets(V); E = rad.Enc(V); fans = {}
    assert sorted(map(frozenset, F)) == sorted(map(frozenset, E.F)) or set(map(frozenset, F)) == set(map(frozenset, E.F))
    nbh = lambda u, x: sorted({(u + 1) % V, (u - 1) % V, (u + 2) % V, (u - 2) % V, (u + 3) % V, x} - {u})
    cases = []
    for u in range(V):
        x = rng.choice([k for k in range(V) if k != u])
        W = nbh(u, x)
        for r in range(len(W) + 1):
            for N in itertools.combinations(W, r):
                for side in (1, -1): cases.append((u, N, side)); fans[(u, N, side)] = E.fan(u, N, side)
    sol = Glucose4(bootstrap_with=E.cl)
    for trial in range(6 if V <= 10 else 3):
        P = randpts(V, rng); L = lift(P); chi = chirotope(L)
        assert sol.solve(assumptions=units(E, chi)); model = set(l for l in sol.get_model() if l > 0)
        for (u, N, side) in cases:
            Pl, Ml = fans[(u, N, side)]
            theirs = [(p in model) - (m in model) for p, m in zip(Pl, Ml)]
            mine = fan_signs(chi, V, u, N, side, F); geo = fan_geom(L, u, N, side, F)
            ex = linkdeg(twist(L, N), u, randu(rng), F)
            ok = theirs == mine == geo and sum(mine) == ex
            st[('A', V, 'ok' if ok else 'FAIL')] += 1
            if not ok and st[('A', V, 'FAIL')] < 4: print('FAIL A', V, P, u, N, side, theirs, mine, geo, ex)
            if ((u + side) % V) in N: st[('A: cases with the test vertex in N', V)] += 1
            if ((u - side) % V) in N: st[('A: cases with the apex in N', V)] += 1
    sol.delete()
# ---------- B
for V in (7, 8, 9, 10, 11, 12, 13):
    F = facets(V)
    for trial in range(4):
        P = randpts(V, rng); L = lift(P); assert deg(L, randu(rng), F) == 0
        sets = [(0, 1), (0, 2), (0, 1, 2), (0, 1, 3), (0, 2, 4), (V - 1, 0, 1, 2), (0, 1, 3, 4), (0, 2, 4, 6)] + \
               [tuple(sorted(rng.sample(range(V), rng.randint(1, 4)))) for _ in range(4)]
        for U in sets:
            D = -deg(twist(L, U), randu(rng), F)
            for p in itertools.permutations(U):
                s = sum(linkdeg(twist(L, p[:i]), p[i], randu(rng), F) for i in range(len(U)))
                st[('B', 'ok' if s == D else 'FAIL')] += 1
                if s != D: print('FAIL B', V, P, U, p, s, D)
# ---------- C
for V in (7, 8, 9, 10, 11):
    E = rad.Enc(V); nR = len(E.cl)
    for six in itertools.combinations(range(V), 6): E.gp(six)
    from math import comb
    assert nR == 2 * comb(V, 5) and len(E.cl) - nR == 16 * 15 * comb(V, 6), (V, nR, len(E.cl))
    sol = Glucose4(bootstrap_with=E.cl)
    for trial in range(20):
        P = randpts(V, rng); chi = chirotope(lift(P)); a = units(E, chi)
        st[('C real chirotope satisfies all (R)+GP clauses', V, sol.solve(assumptions=a))] += 1
        st[('C mirror chirotope satisfies all clauses', V, sol.solve(assumptions=[-x for x in a]))] += 1
        b = list(a); i = rng.randrange(len(b)); b[i] = -b[i]
        st[('C one sign flipped: still satisfies (not an error either way)', V, sol.solve(assumptions=b))] += 1
        c = [x * rng.choice((1, -1)) for x in a]
        st[('C random signs satisfy (expected False)', V, sol.solve(assumptions=c))] += 1
    sol.delete()
# ---------- E  (V = 7: brute force each 6-set over its 15 chirotope variables)
E7 = rad.Enc(7)
for six in itertools.combinations(range(7), 6):
    n0 = len(E7.cl); E7.gp(six); cls = E7.cl[n0:]; S4 = list(itertools.combinations(six, 4)); vid = [E7.var[S] for S in S4]
    bad = 0
    for bits in itertools.product((1, -1), repeat=15):
        val = dict(zip(vid, bits)); chi = dict(zip(S4, bits))
        sat = all(any(val[abs(l)] * (1 if l > 0 else -1) > 0 for l in c) for c in cls)
        okgp = True
        for sg in itertools.combinations(six, 2):
            a, b, c, d = [k for k in six if k not in sg]
            g = lambda *t: chiN(chi, sg + t, ())
            t3 = (g(a, b) * g(c, d), -g(a, c) * g(b, d), g(a, d) * g(b, c))
            if t3[0] == t3[1] == t3[2]: okgp = False
        bad += sat != okgp
    st[('E: 6-set %s: assignments where rad.py GP clauses differ from "no relation has three terms of one sign"' % (six,), bad)] += 1
# ---------- D
for V in (8, 9, 10, 11):
    F = facets(V)
    for trial in range(10):
        P = randpts(V, rng); U = tuple(sorted(rng.sample(range(V), rng.randint(1, 4)))); L = lift(P)
        D = deg(twist(L, U), randu(rng), F)
        Pm = [(-p[0], p[1], p[2]) for p in P]; Lm = lift(Pm)
        st[('D mirror: deg flips and all chi flip', D == -deg(twist(Lm, U), randu(rng), F) and all(chirotope(Lm)[S] == -c for S, c in chirotope(L).items()))] += 1
        for name, perm in (('rotation k->k+1', lambda k: (k + 1) % V), ('reflection k->-k', lambda k: (-k) % V), ('reflection k->3-k', lambda k: (3 - k) % V)):
            P2 = [None] * V
            for k in range(V): P2[perm(k)] = P[k]
            U2 = tuple(sorted(perm(k) for k in U))
            st[('D ' + name + ': deg L^(U) unchanged', deg(twist(lift(P2), U2), randu(rng), F) == D)] += 1
for k, v in sorted(st.items(), key=str): print(v, k)
