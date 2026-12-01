# Is the hypothesis of Theorem Q sharp?  (a) a vertex of Z at distance 2 from the pair; (b) two vertices of Z adjacent.
# Real maps: random + hill-climbing, every twist used as base map. Reported: best 2|S| - h(V-2-h) (positive = Theorem Q's bound exceeded).
import sys, random, itertools, collections, time
from core import *
from shapes import *
from t3_hill import climb, score
def canon(U, V): return min(tuple(sorted((s * (u - r)) % V for u in U)) for r in range(V) for s in (1, -1))
def shapes_dist2(V, kmax=3):
    """pair (0,1) + sparse Z in {3..V-2}, not adjacent to... Z may use 3 or V-2 (distance 2 from the pair), at least one of them"""
    out = {}
    for Z in sparse_subsets(list(range(3, V - 1)), V, kmax):
        if Z and (3 in Z or V - 2 in Z): U = (0, 1) + Z; out[canon(U, V)] = len(U)
    return out
def shapes_adjZ(V, kmax=3):
    """pair (0,1) + Z in {4..V-3} with exactly one adjacent pair inside Z"""
    out = {}
    for k in range(2, kmax + 1):
        for Z in itertools.combinations(range(4, V - 2), k):
            if sum(1 for a in Z if a + 1 in Z) == 1: U = (0, 1) + Z; out[canon(U, V)] = len(U)
    return out
def all_rot(cls, V):
    out = []
    for U, h in cls.items():
        seen = set()
        for r in range(V):
            for s in (1, -1):
                W = tuple(sorted((s * u + r) % V for u in U))
                if W not in seen: seen.add(W); out.append((W, h * (V - 2 - h)))
    return out
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); budget = float(sys.argv[2])
    for name, fn in (('(a) Z has a vertex at distance 2 from the pair', shapes_dist2), ('(b) two vertices of Z adjacent', shapes_adjZ)):
        print(name, flush=True)
        for V in [int(v) for v in sys.argv[3].split(',')]:
            cls = fn(V)
            if not cls: continue
            sh = all_rot(cls, V); b = (V - 3) // 2
            # per class: random maps first
            per = collections.defaultdict(lambda: -99); t0 = time.time()
            while time.time() - t0 < budget / 3:
                T = Tab(gen(V, rng))
                for U, b2 in sh:
                    c = canon(U, V); per[c] = max(per[c], 2 * int(np.abs(T.S[T.Ns ^ mask(U)] - T.S).max()) - b2)
            g, a = climb(V, sh, rng, 2 * budget / 3, '   hill-climb', sys.stdout)
            if a: c = canon(a[0], V); per[c] = max(per[c], g[0])
            viol = {c: v for c, v in per.items() if v > 0}
            print(f'   V={V} (b={b}): {len(cls)} classes; best excess per class over Theorem Q bound: max {max(per.values())}; classes exceeding the bound: {viol}', flush=True)
            if g[0] > 0: print('     witness map for', a[0], ':', a[1], flush=True)
