# Referee's exact reproduction of F1 (max S over all pairs/triples, the |U|=4 failure), F2 (w_y=b => w_xy=1?), F3 (orderings).
import sys, json, random, itertools, collections
sys.path.insert(0, '/home/claude/ref')
from td import *
D = sys.argv[1]
rng = random.Random(5)
maps = {k: Map(v) for k, v in json.load(open(D + '/maps.json')).items()}
for V in (7, 9, 11, 13): maps[f'cyc{V}'] = Map(cyc_int(V))
for V in (8, 10, 12, 14): maps[f'cyc{V}(even)'] = Map(cyc_int(V))
for V in (9, 10, 11, 12): maps[f'myrnd{V}'] = rand_map(V, rng)
f2fail = 0
for name, m in maps.items():
    V, b = m.V, m.b
    deg = m.deg(rng)
    if deg < 0:                      # normalise to deg >= 0 by a reflection (as the authors do)
        m = Map([[-int(r[0])] + [int(x) for x in r[1:]] for r in m.C], big=m.big); deg = m.deg(rng)
    W = {T: m.w(T, rng) for T in m.faces}
    cache = {}
    def S(U):
        U = tuple(sorted(U))
        if U not in cache:
            cache[U] = sum((-1) ** (len(T) - 1) * W[T] for r in (1, 2, 3, 4) for T in itertools.combinations(U, r) if T in m.faces)
        return cache[U]
    adj = lambda x, y: (x - y) % V in (1, V - 1)
    mp = {'adj': -99, 'non': -99}; arg = {}
    for x, y in itertools.combinations(range(V), 2):
        k = 'adj' if adj(x, y) else 'non'; s = S((x, y))
        if s > mp[k]: mp[k] = s; arg[k] = (x, y)
    m3 = max(S(T) for T in itertools.combinations(range(V), 3))
    m4 = max((S(T), T) for T in itertools.combinations(range(V), 4))
    f4 = 4 * (2 * b + 1 - 4) // 2
    # F2
    wv = [W[(v,)] for v in range(V)]; loc = collections.Counter()
    for y in range(V):
        if wv[y] != b: continue
        for x in range(V):
            if x == y or adj(x, y): continue
            loc[W[tuple(sorted((x, y)))]] += 1
    bad = sum(c for k, c in loc.items() if k != 1)
    # F3
    good = tot = 0
    if name in json.load(open(D + '/maps.json')) or name.startswith('cyc'):
        for hp in itertools.combinations(range(V), 3):
            l = cross4(m.C[hp[0]], m.C[hp[1]], m.C[hp[2]])
            for sg in (1, -1):
                U = [x for x in range(V) if sg * dot(l, m.C[x]) > 0]; h = len(U)
                if not (2 <= h <= b) or h > 5: continue
                assert S(U) == deg                      # A2 again
                tot += 1; ok_any = False
                for perm in itertools.permutations(U):
                    if all(S(perm[:r + 1]) - (S(perm[:r]) if r else 0) <= b - r for r in range(h)): ok_any = True; break
                good += ok_any
    print(f"{name}: V {V} b {b} deg {deg} | F1 max S pairs non-adj {mp['non']} adj {mp['adj']} (2b-1={2*b-1}) "
          f"max S triples {m3} (3b-3={3*b-3}) | max S 4-sets {m4[0]} at {m4[1]} (f_b(4)={f4}) "
          f"| F2 at vertices with w=b, non-adjacent edge windings {dict(loc)} -> violations {bad} "
          f"| F3 half-space sets with a good ordering {good} of {tot}", flush=True)
    if name == 'V12_d10_57': print('   S({1,8,10,11}) =', S((1, 8, 10, 11)))
