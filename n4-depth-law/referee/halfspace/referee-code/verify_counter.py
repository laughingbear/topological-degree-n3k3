# Exact verification (integer arithmetic, td.py) of counterexample candidates printed by attack.py.
import sys, json, random, itertools
sys.path.insert(0, '/home/claude/ref')
from td import *
rng = random.Random(4)
lines = open(sys.argv[1]).read().split('\n')
for i, ln in enumerate(lines):
    if 'COUNTEREXAMPLE CANDIDATE' not in ln: continue
    target = ln.split()[0]; C = json.loads(lines[i + 1].split('BEST_MAP')[1])
    m = Map(C); V, b = m.V, m.b
    assert m.all_minors_nonzero()
    degs = {m.deg(rng) for _ in range(4)}; assert len(degs) == 1; deg = degs.pop()
    W = {}
    for T in m.faces:
        vals = {m.w(T, rng) for _ in range(3)}; assert len(vals) == 1; W[T] = vals.pop()
    r = 2 if target == 'pair' else 3
    S = lambda U: sum((-1) ** (len(T) - 1) * W[T] for k in (1, 2, 3, 4) for T in itertools.combinations(U, k) if T in m.faces)
    val, U = max((abs(S(U)), U) for U in itertools.combinations(range(V), r))
    s = S(U)
    if s < 0:      # reflect the map (negate first coordinate): all link degrees change sign
        C = [[-row[0]] + row[1:] for row in C]; m = Map(C); deg = m.deg(rng)
        W = {T: m.w(T, rng) for T in m.faces}; s = S(U)
    tw = [m.twist(U).deg(rng) for _ in range(3)]
    bound = 2 * b - 1 if r == 2 else 3 * b - 3
    print(f"{target} V={V} b={b}: EXACT  S({set(U)}) = {s} > bound {bound}: {s > bound} | deg(C) = {deg}, deg(C^(U)) = {tw} "
          f"(difference {deg - tw[0]}) | terms: w_v = {[W[(x,)] for x in U]}, w_edges = {[W[e] for e in itertools.combinations(U, 2)]}"
          + (f", w_triangle = {W.get(U, 'not a face')}" if r == 3 else '') + f" | all w_v: {[W[(v,)] for v in range(V)]}")
    print('   map (integer rows C_0..C_{V-1}):', json.dumps(C))
