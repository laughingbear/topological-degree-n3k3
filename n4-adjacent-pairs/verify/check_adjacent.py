"""Exact checks (integers, stdlib only) for the ninth addendum (README sections 2-4).

  Lemma M   on every slot of every vertex: "covers" (definition (W)) <=> p = q = tau_{j+1} = -tau_j
  Theorem A every adjacent pair at odd V >= 7: |S| <= 2b - 2   (and 2b - 1 at even V, published)
  Theorem Q every U = {y, y+1} + Z, Z pairwise non-adjacent in {y+4..y-3}: |S(U)| <= h(V-2-h)/2
  witnesses the referee's maps: Theorem A fails at V = 5; the bound of Theorem Q fails without its hypotheses
Usage:  python3 -I check_adjacent.py [maps per V] [seed]      (default 30 maps for each V = 7..12, seed 1)
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact import Map, det4, sgn

def random_map(V, rng):
    while True:
        if rng.random() < 0.5:
            C = [[rng.randint(-40, 40) for _ in range(4)] for _ in range(V)]
        else:
            ts = sorted(rng.sample(range(-30, 31), V)); s = [rng.choice((1, 1, -1)) for _ in range(V)]
            C = [[s[i] * (-1) ** i * t ** k + (rng.randint(-2, 2) if k == 0 else 0) for k in range(4)] for i, t in enumerate(ts)]
        try:
            M = Map(C)
        except ValueError:
            continue
        if M.all_minors_nonzero(): return M

def lemma_m(M):
    C, V = M.C, M.V; n = bad = 0
    for y in range(V):
        a, q = (y - 1) % V, (y + 1) % V
        tau = {k: sgn(det4([C[a], C[y], C[k], C[q]])) for k in range(V) if k not in (a, y, q)}
        for i in range(2, V - 2):
            j, j1 = (y + i) % V, (y + i + 1) % V
            D = det4([C[a], C[y], C[j], C[j1]]); t = tuple(-x for x in C[q])
            co = [det4([t, C[y], C[j], C[j1]]) * D, det4([C[a], C[y], t, C[j1]]) * D, det4([C[a], C[y], C[j], t]) * D]
            covers = all(c > 0 for c in co)
            p, qq = sgn(D), sgn(det4([C[y], C[q], C[j], C[j1]]))
            n += 1; bad += covers != (p == qq == tau[j1] == -tau[j])
    return n, bad

def q_sets(V):
    out = []
    for k in range(0, V):
        for Z in itertools.combinations(range(4, V - 2), k):
            if all(Z[i + 1] - Z[i] >= 2 for i in range(k - 1)): out.append(Z)
    return out

def main():
    per_V = int(sys.argv[1]) if len(sys.argv) > 1 else 30; rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    t = dict(maps=0, slots=0, A=0, Aeq=0, Q=0, Qeq=0); bad = 0
    for V in range(7, 13):
        b = (V - 3) // 2; QS = q_sets(V)
        for _ in range(per_V):
            M = random_map(V, rng); t['maps'] += 1
            n, f = lemma_m(M); t['slots'] += n; bad += f
            u, _ = M.generic_u(rng); d0 = sum(sgn(D) for D, p in zip(M.D, M.negsets(u)) if not p)
            def S(U):
                Mn = M.negate(set(U)); return d0 - sum(sgn(D) for D, p in zip(Mn.D, Mn.negsets(u)) if not p)
            lim = 2 * b - 2 if V % 2 else 2 * b - 1
            for y in range(V):
                s = abs(S((y, (y + 1) % V))); t['A'] += 1; t['Aeq'] += s == lim
                if s > lim: bad += 1; print('THEOREM A FAILS', V, y, M.C)
                for Z in QS:
                    U = [y, (y + 1) % V] + [(y + z) % V for z in Z]; h = len(U); s = abs(S(U))
                    t['Q'] += 1; t['Qeq'] += s == h * (V - 2 - h) // 2
                    if 2 * s > h * (V - 2 - h): bad += 1; print('THEOREM Q FAILS', V, U, M.C)
        print(f'V={V} done: {t}', flush=True)
    print(f"maps {t['maps']} (V = 7..12); Lemma M: {t['slots']} slots; Theorem A (odd V) / published 2b - 1 (even V): {t['A']} pairs, "
          f"equality in {t['Aeq']}; Theorem Q: {t['Q']} sets, equality in {t['Qeq']}; failures: {bad}")
    # the referee's witnesses (README section 5)
    rng2 = random.Random(5)
    def Sw(C, U):
        M = Map(C); assert M.all_minors_nonzero(); return M.deg(rng2) - M.negate(set(U)).deg(rng2)
    e = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [-1, -1, -1, -1]]
    w1 = Sw(e, {0, 1})
    w2 = Sw([[2, 7, -49, 343], [2, -3, 9, -27], [-1, 1, -1, -1], [0, -10, -100, 1000], [1, 20, 400, 8000], [2, -19, 361, -6859]], {0, 1, 2})
    w3 = Sw([[6, 9, 114, 848], [-1, -12, -121, -1294], [9, 22, 316, 3170], [-202, 146, -487, -192], [-3, 13, -85, 644], [2, -6, 33, -296], [-3, 2, -14, 157]], {0, 1, 3, 5})
    print(f'witness V = 5, U = {{0,1}}: |S| = {abs(w1)} > 2b - 2 = 0 (Theorem A needs V >= 7)')
    print(f'witness V = 6, U = {{0,1,2}}: |S| = {abs(w2)} > h(V-2-h)/2 = 1.5 (the refuted Conjecture R)')
    print(f'witness V = 7, U = {{0,1,3,5}}: |S| = {abs(w3)} > h(V-2-h)/2 = 2 (a vertex at distance 2 from the pair)')
    ok = abs(w1) == 1 and abs(w2) == 2 and abs(w3) == 3
    sys.exit(1 if bad or not ok else 0)

if __name__ == "__main__":
    main()
