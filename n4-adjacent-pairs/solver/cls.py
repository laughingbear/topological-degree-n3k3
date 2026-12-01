import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-sparse-and-V14', 'solver'))
import collections, sys
from phi import minphi
from gtab import types, load
def sig(U, V):
    h = len(U); g = [(U[(i + 1) % h] - U[i]) % V for i in range(h)]
    return (sum(x == 1 for x in g), sum(x == 2 for x in g))      # (#adjacent pairs, #distance-2 gaps)
if __name__ != "__main__": raise ImportError
V = int(sys.argv[1]); b = (V - 3) // 2
for h in (4, 5):
    need = h * (h - 1) // 2; sv = load(V, h); T = collections.defaultdict(lambda: [0, 0, 0, 0])
    for U in types(V, h):
        m, _ = minphi(V, U); d = sv.get(U); r = T[sig(U, V)]; r[0] += 1; r[1] += m >= need; r[2] += (d is not None and d >= need); r[3] += (d is not None and d < need)
    print(f'V={V} h={h}: (adjacent pairs, distance-2 gaps): [classes, settled by lemmas X+ADJ, law true at pattern level, law FALSE at pattern level]')
    for k in sorted(T): print('   ', k, T[k])
