# Third, fully separate check of the Pair/Triple counterexamples: (i) Fraction Gaussian elimination written from scratch here,
# (ii) the AUTHORS' own float routine fr.deg (code/fr.py), both applied to C and to C with U negated.
import sys, json, random, itertools
from fractions import Fraction
import numpy as np
sys.path.insert(0, sys.argv[1]); import fr
rng = random.Random(8)
def deg_frac(C, u):
    V = len(C); tot = 0
    for i in range(V):
        for j in range(i + 1, V):
            G = [i, (i + 1) % V, j, (j + 1) % V]
            if len(set(G)) < 4: continue
            A = [[Fraction(C[g][r]) for g in G] + [Fraction(u[r])] for r in range(4)]; det = Fraction(1)
            for c in range(4):
                p = next(r for r in range(c, 4) if A[r][c] != 0)
                if p != c: A[c], A[p] = A[p], A[c]; det = -det
                det *= A[c][c]; pv = A[c][c]; A[c] = [x / pv for x in A[c]]
                for r in range(4):
                    if r != c: f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
            co = [A[r][4] for r in range(4)]; assert all(x != 0 for x in co)
            if all(x > 0 for x in co): tot += 1 if det > 0 else -1
    return tot
txt = open('/home/claude/ref/out/counterexamples_verified.txt').read().split('\n')
for k in range(0, len(txt) - 1, 2):
    head = txt[k]; C = json.loads(txt[k + 1].split(':', 1)[1])
    U = eval(head.split('S(')[1].split(')')[0]); V = len(C); b = (V - 3) // 2
    C2 = [[-x for x in row] if i in U else row for i, row in enumerate(C)]
    d = {deg_frac(C, [rng.randint(-99, 99) for _ in range(4)]) for _ in range(3)}
    d2 = {deg_frac(C2, [rng.randint(-99, 99) for _ in range(3)] + [rng.randint(1, 99)]) for _ in range(3)}
    nr = np.random.default_rng(5)
    a = {fr.deg(np.array(C, float), nr) for _ in range(3)}; a2 = {fr.deg(np.array(C2, float), nr) for _ in range(3)}
    bound = 2 * b - 1 if len(U) == 2 else 3 * b - 3
    print(f"V={V} U={sorted(U)}: Fraction: deg(C)={d}, deg(C^(U))={d2}; authors' fr.deg: {a}, {a2}; S(U) = {d.pop() - d2.pop()} vs conjectured bound {bound}")
