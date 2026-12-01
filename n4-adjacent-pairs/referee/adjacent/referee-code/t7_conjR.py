# Conjecture R on real maps: U whose blocks are pairwise at cyclic distance >= 3 (every gap is 1 or >= 3), at least two adjacencies
# or a block of >= 3 (the cases not covered by Theorems P, Q).  bound: |S(U)| <= h(V-2-h)/2.
import sys, random, itertools, collections, time
from core import *
from t3_hill import climb
def canon(U, V): return min(tuple(sorted((s * (u - r)) % V for u in U)) for r in range(V) for s in (1, -1))
def gaps(U, V): U = sorted(U); h = len(U); return [(U[(i + 1) % h] - U[i]) % V for i in range(h)]
def r_classes(V, hmax):
    out = set()
    for h in range(2, hmax + 1):
        for U in itertools.combinations(range(V), h):
            if 0 in U:
                g = gaps(U, V)
                if all(x == 1 or x >= 3 for x in g) and g.count(1) >= 1: out.add(canon(U, V))
    return sorted(out)
def rots(U, V): return sorted({tuple(sorted((s * u + r) % V for u in U)) for r in range(V) for s in (1, -1)})
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); budget = float(sys.argv[2]); mode = sys.argv[3]
    if mode == 'scan':
        for V in [int(v) for v in sys.argv[4].split(',')]:
            b = (V - 3) // 2; cl = r_classes(V, V - 1); per = collections.defaultdict(lambda: -99); wit = {}; t0 = time.time(); n = 0
            while time.time() - t0 < budget:
                m = gen(V, rng); T = Tab(m); n += 1
                for c in cl:
                    h = len(c)
                    for U in rots(c, V)[:V]:
                        d = np.abs(T.S[T.Ns ^ mask(U)] - T.S); mx = int(d.max())
                        if mx > per[c]: per[c] = mx; wit[c] = (U, int(d.argmax()), m.C)
            print(f'V={V} b={b}: {len(cl)} classes with a block of size >= 2 and all gaps 1 or >= 3; {n} maps (all twists)')
            for c in cl:
                h = len(c); lim = h * (V - 2 - h) / 2; flag = '  <-- EXCEEDS the bound of Conjecture R' if per[c] > lim else ''
                if flag or h <= b + 1: print(f'   h={h} U={c} gaps={gaps(c, V)}: max |S| = {per[c]}  h(V-2-h)/2 = {lim}{"  (h<=b)" if h <= b else ""}{flag}')
                if flag and h <= b: print('      witness: U =', wit[c][0], 'base twist mask =', wit[c][1], 'C =', wit[c][2])
            nv = [c for c in cl if per[c] > len(c) * (V - 2 - len(c)) / 2]
            print(f'   classes exceeding: {len(nv)} of {len(cl)}; of these with h <= b: {[c for c in nv if len(c) <= b]}', flush=True)
    else:
        V = int(sys.argv[4]); U = tuple(int(t) for t in sys.argv[5].split(',')); h = len(U)
        sh = [(W, h * (V - 2 - h)) for W in rots(U, V)]
        g, a = climb(V, sh, rng, budget, f'Conjecture R hill-climb U={U}', sys.stdout)
        print(f'   best |S| = {(g[0] + h * (V - 2 - h)) / 2}, bound {h * (V - 2 - h) / 2}')
        if g[0] > 0: print('   *** exceeds; witness', a)
