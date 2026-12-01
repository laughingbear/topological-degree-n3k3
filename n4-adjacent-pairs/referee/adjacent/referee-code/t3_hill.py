# Hill-climbing on real integer maps, trying to break a bound.  A "target" gives, for a tabulated map, the largest excess
#   2|S(U)| - bound2(U)   over all sets U of the given shape AND all 2^V base twists (plus the number of places it is attained).
# modes: A (adjacent pair, bound 2b-2 odd V / 2b-1 even V), Q (Theorem Q shapes), custom shapes via function.
import random, sys, time, collections
from core import *
from shapes import *
def shapes_A(V): return [((y, (y + 1) % V), 2 * (2 * ((V - 3) // 2) - (2 if V % 2 else 1))) for y in range(V)]
def shapes_Q(V, kmin=1):
    out = []
    for y in range(V):
        for Z in q_shapes(V, y):
            if len(Z) >= kmin: h = len(Z) + 2; out.append(((y, (y + 1) % V) + Z, h * (V - 2 - h)))
    return out
def score(T, shapes):
    best = -10 ** 9; cnt = 0; arg = None
    for U, b2 in shapes:
        d = np.abs(T.S[T.Ns ^ mask(U)] - T.S); mx = 2 * int(d.max()) - b2
        if mx > best: best, cnt, arg = mx, int((d == d.max()).sum()), U
        elif mx == best: cnt += int((d == d.max()).sum())
    return best, cnt, arg
def mutate(C, rng):
    C = [r[:] for r in C]; r = rng.random(); i = rng.randrange(len(C))
    if r < 0.5: C[i][rng.randrange(4)] += rng.choice((-3, -2, -1, 1, 2, 3)) * rng.choice((1, 1, 5, 40))
    elif r < 0.7: C[i] = [-v for v in C[i]]
    elif r < 0.85: s = max(1, max(abs(v) for row in C for v in row) // 3); C[i] = [rng.randint(-s, s) for _ in range(4)]
    else:
        j = rng.randrange(len(C)); c = rng.choice((-2, -1, 1, 2)); C[i] = [a + c * b for a, b in zip(C[i], C[j])] if i != j else C[i]
    return C
def climb(V, shapes, rng, budget, label, log):
    t0 = time.time(); gbest = (-10 ** 9, 0); garg = None; runs = 0; steps = 0
    while time.time() - t0 < budget:
        m = gen(V, rng); cur = score(Tab(m), shapes); C = m.C; runs += 1; stall = 0
        while stall < 150 and time.time() - t0 < budget:
            C2 = mutate(C, rng); m2 = Map(C2); steps += 1
            if not m2.ok or max(abs(v) for r in C2 for v in r) > 10 ** 6: stall += 1; continue
            sc = score(Tab(m2), shapes)
            if sc[:2] >= cur[:2]:
                stall = 0 if sc[:2] > cur[:2] else stall + 1; C, cur = C2, sc
            else: stall += 1
        if cur[:2] > gbest: gbest, garg = cur[:2], (cur[2], C)
    print(f'{label} V={V}: {runs} restarts, {steps} steps; best excess 2|S|-bound2 = {gbest[0]} (attained {gbest[1]}x) at U={garg[0]}', file=log, flush=True)
    return gbest, garg
if __name__ == "__main__":
    mode = sys.argv[1]; rng = random.Random(int(sys.argv[2])); budget = float(sys.argv[3]); Vs = [int(v) for v in sys.argv[4].split(',')]
    for V in Vs:
        sh = shapes_A(V) if mode == 'A' else shapes_Q(V)
        if not sh: continue
        g, a = climb(V, sh, rng, budget, 'Theorem ' + mode, sys.stdout)
        if g[0] > 0: print('  *** BOUND BROKEN ***', a)
