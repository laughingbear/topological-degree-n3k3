# Independent check: ALL 5^10 colourings (no symmetry reduction), numpy.   python3 brute.py spheres10.json.gz idx ...
import json, gzip, sys, itertools, numpy as np
L = json.load(gzip.open(sys.argv[1]))
def orient(F):   # independent of common.py
    tri = {}
    for f in F:
        for i in range(4): tri.setdefault(f[:i] + f[i+1:], []).append((f, i))
    eps = {F[0]: 1}; st = [F[0]]
    while st:
        f = st.pop()
        for i in range(4):
            for g, j in tri[f[:i] + f[i+1:]]:
                if g != f and g not in eps: eps[g] = -eps[f] * (-1) ** (i + j); st.append(g)
    return eps
sgn = np.zeros(625, dtype=np.int8)
for p in itertools.permutations(range(4)):
    s = 1
    for a in range(4):
        for b in range(a + 1, 4):
            if p[a] > p[b]: s = -s
    sgn[p[0] * 125 + p[1] * 25 + p[2] * 5 + p[3]] = s
allc = np.array(list(itertools.product(range(5), repeat=10)), dtype=np.int16)
for idx in map(int, sys.argv[2:]):
    F = [tuple(sorted(f)) for f in L[idx]]; eps = orient(F); deg = np.zeros(len(allc), dtype=np.int16)
    for f in F:
        deg += eps[f] * sgn[allc[:, f[0]] * 125 + allc[:, f[1]] * 25 + allc[:, f[2]] * 5 + allc[:, f[3]]]
    print(f'sphere {idx}: max |deg| over all 5^10 colourings = {int(np.abs(deg).max())}; attained: {sorted(set(np.abs(deg).tolist()))}', flush=True)
