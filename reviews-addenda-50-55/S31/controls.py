# S31: controls for check67.py and a third face test (facet enumeration), all exact integers.
import sys, itertools, random, copy, io, contextlib
sys.path.insert(0, '/home/claude/new-ways/second/S31')
import check67 as C
from fractions import Fraction

fn = sys.argv[1]
# 1. determinant routine vs. a Fraction Gaussian elimination on random sets
def det_frac(rows):
    a = [[Fraction(x) for x in r] for r in rows]; n = len(a); d = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if a[r][i] != 0), None)
        if p is None: return 0
        if p != i: a[i], a[p] = a[p], a[i]; d = -d
        d *= a[i][i]
        for r in range(i + 1, n):
            f = a[r][i] / a[i][i]; a[r] = [x - f * y for x, y in zip(a[r], a[i])]
    return d
random.seed(5)
P, gridT, names = None, None, None
with contextlib.redirect_stdout(io.StringIO()):
    P, gridT, names = C.main(fn, 6, 7)
vec = [P[v] for v in names]
bad = 0
for _ in range(300):
    S = random.sample(range(len(vec)), 5)
    if C.det([vec[i] for i in S]) != det_frac([vec[i] for i in S]): bad += 1
print('det vs Fraction elimination: mismatches', bad, 'of 300')
print('det of a singular set (row repeated):', C.det([vec[0], vec[1], vec[2], vec[3], vec[0]]))

# 2. third face test: enumerate facets (4-sets with all other vectors strictly on one side) and the triangles in them
n = len(vec); facets = []
for S in itertools.combinations(range(n), 4):
    sg = set()
    for x in range(n):
        if x in S: continue
        d = C.det([vec[i] for i in S] + [vec[x]]); sg.add((d > 0) - (d < 0))
        if len(sg) > 1: break
    if len(sg) == 1 and 0 not in sg: facets.append(S)
tri = set()
for S in facets:
    for t in itertools.combinations(S, 3): tri.add(frozenset(names[i] for i in t))
edges = set()
for t in tri:
    for e in itertools.combinations(sorted(t), 2): edges.add(e)
verts = set().union(*tri)
F = len(facets); T = len(tri); E = len(edges); V = len(verts)
print('f-vector (V,E,T,F) =', (V, E, T, F), ' Euler V-E+T-F =', V - E + T - F, ' 2T = 4F:', 2 * T == 4 * F)
print('grid triangles among triangles of facets:', sum(1 for t in gridT if t in tri), 'of', len(gridT))
print('vertices of the facet complex = all labels:', verts == set(names))
# test (B) on all triples equals the facet-complex triangles?
cntB = 0; agree = True
for t in itertools.combinations(names, 3):
    T3 = [P[v] for v in t]; U = C.nullspace_int(T3, 5); fs = frozenset(t)
    okB = False
    if len(U) == 2:
        q = [(C.dot(U[0], P[v]), C.dot(U[1], P[v])) for v in names if v not in t]
        if not any(x == (0, 0) for x in q):
            cr = lambda u, w: u[0] * w[1] - u[1] * w[0]
            okB = any(all(cr(a, b) > 0 or (cr(a, b) == 0 and C.dot(a, b) > 0) for b in q) for a in q)
    cntB += okB; agree &= (okB == (fs in tri))
print('test (B) on all', len(list(itertools.combinations(names, 3))), 'triples: passes', cntB, '; agrees with facet complex:', agree)
# edge degrees of grid edges
deg = {}
for S in facets:
    for e in itertools.combinations(sorted(names[i] for i in S), 2): deg[e] = deg.get(e, 0) + 1
gE = [e for t in gridT for e in itertools.combinations(sorted(t), 2)]
from collections import Counter
print('facets per grid edge:', sorted(Counter(deg[e] for e in gE).items()))

# 3. controls: corrupt the file and re-run check67
src = open(fn).read().splitlines()
def run(lines, K=6, M=7):
    p = '/tmp/s31_ctrl.txt'; open(p, 'w').write('\n'.join(lines) + '\n')
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        try: C.main(p, K, M)
        except Exception as ex: print('EXC', ex)
    return [l for l in out.getvalue().splitlines() if l.startswith('FAIL') or l.startswith('EXC')]
i = src.index('POINTS') + 1
L = list(src); t = L[i].split(); t[2] = str(int(t[2]) + 1); L[i] = ' '.join(t)
print('control coord+1 on', t[0], '->', run(L))
L = list(src); pts = {l.split()[0]: l for l in src[src.index('POINTS')+1:src.index('FUNCTIONALS')]}
a1 = [int(x) for x in pts['a1'].split()[1:]]; a2 = [int(x) for x in pts['a2'].split()[1:]]
j = [k for k, l in enumerate(L) if l.split() and l.split()[0] == 'a0'][0]
L[j] = 'a0 ' + ' '.join(str(x + y) for x, y in zip(a1, a2))
print('control a0 := a1 + a2 ->', run(L))
print('control read as 7x6 ->', run(src, 7, 6)[:2])
