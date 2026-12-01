"""Checks behind every number in the note.  python3 -I notecheck.py PKGDIR
Uses the package helpers (orientation, degree on all five target facets, facet subdivision, degree moves)."""
import sys, os, json, gzip, lzma, re, itertools, random
from fractions import Fraction
PKG = sys.argv[1]; sys.path.insert(0, os.path.join(PKG, 'code'))
from common import orient, degrees, signed, subdivide, plus_one, links_ok
import pynauty
L = json.load(gzip.open(os.path.join(PKG, 'data/spheres10.json.gz')))
EX = {e['name']: e for e in json.load(open(os.path.join(PKG, 'data/examples.json')))}
def cert(F):
    vs = sorted({v for f in F for v in f}); idx = {v: i for i, v in enumerate(vs)}; n = len(vs)
    adj = {i: [] for i in range(n + len(F))}
    for j, f in enumerate(F): adj[n + j] = [idx[v] for v in f]
    return pynauty.certificate(pynauty.Graph(n + len(F), adjacency_dict=adj, vertex_coloring=[set(range(n)), set(range(n, n + len(F)))]))
def shellable(F, tries=200):
    """greedy randomised shelling of a pure 3-dim complex; a shelling of a closed pseudomanifold certifies a PL 3-sphere"""
    F = [tuple(sorted(f)) for f in F]
    for t in range(tries):
        random.seed(t); order = [F[0]]; faces = set(itertools.chain.from_iterable(itertools.combinations(F[0], k) for k in range(1, 5)))
        rest = F[1:]; ok = True
        while rest:
            random.shuffle(rest); placed = False
            for s in rest:
                tris = [tr for tr in itertools.combinations(s, 3) if tr in faces]
                if not tris: continue
                gen = set(itertools.chain.from_iterable(itertools.combinations(tr, k) for tr in tris for k in range(1, 4)))
                old = {fa for k in range(1, 4) for fa in itertools.combinations(s, k) if fa in faces}
                if old == gen:
                    order.append(s); faces |= set(itertools.chain.from_iterable(itertools.combinations(s, k) for k in range(1, 5)))
                    rest.remove(s); placed = True; break
            if not placed: ok = False; break
        if ok: return True
    return False
def check(F, col, nd=None):
    F = [tuple(sorted(f)) for f in F]; V = len(col); eps = orient(F); per = degrees(F, eps, col)
    assert len(set(per)) == 1, per
    assert links_ok(F, V)
    isnd = all(len({col[v] for v in f}) == 4 for f in F)
    if nd is not None: assert isnd == nd
    return abs(per[0]), isnd
out = []
def say(*a): s = ' '.join(str(x) for x in a); print(s, flush=True); out.append(s)
# 1. Lutz numbers of named census spheres
lut = json.load(open(os.path.join(PKG, 'data/lutz_numbers.json')))
say('Lutz numbers (manifold_3_10_k):', lut)
# 2. named examples: degree on all five targets, links, non-degeneracy, shellability
named = {'#128691 (Thm B, degree 6)': (L[128691], [int(c) for c in '0012341234']),
         '#57765 (degree 5, non-degenerate)': (L[57765], [int(c) for c in '0123442310']),
         '#107236 (seed)': (L[107236], [int(c) for c in '0012344321']),
         '#107427 (seed)': (L[107427], [int(c) for c in '0012344231']),
         '#101272 (seed)': (L[101272], [int(c) for c in '0012343421']),
         'v12_degree7': (EX['v12_degree7']['facets'], EX['v12_degree7']['colouring']),
         'ext11 (degree 6, 11 vertices)': (EX['ext11_93']['facets'], EX['ext11_93']['colouring'])}
for k, (F, col) in named.items():
    d, isnd = check(F, col)
    say(f'{k}: V={len(col)} facets={len(F)} |deg|={d} on all 5 targets, non-degenerate={isnd}, shellable={shellable(F)}')
# 3. exact polytopality of #57765 and #128691 from Firsching's rational realizations
def det(M):
    M = [r[:] for r in M]; n = len(M); s = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return Fraction(0)
        if p != i: M[i], M[p] = M[p], M[i]; s = -s
        s *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    return s
want = {cert([tuple(sorted(f)) for f in L[i]]): i for i in (57765, 128691)}
found = {}
for line in lzma.open(os.path.join(PKG, 'data/firsching_polytopalsimplicialspheres10_4.txt.xz'), 'rt'):
    if not line.strip(): continue
    lab, rest = line.split(':', 1)
    if lab.strip() not in ('i7020', 'i7024'): continue
    P = [[Fraction(x.strip()) for x in p.split(',')] for p in re.findall(r'\[([^\[\]]+)\]', rest)]
    facets = []
    for S in itertools.combinations(range(10), 4):
        sg = set()
        for w in range(10):
            if w in S: continue
            sg.add((det([P[a] + [1] for a in S] + [P[w] + [1]]) > 0))
        if len(sg) == 1: facets.append(S)
    # general position (no 5 points on a hyperplane) holds iff all determinants nonzero
    gp = all(det([P[a] + [1] for a in T]) != 0 for T in itertools.combinations(range(10), 5))
    c = cert(facets); found[lab.strip()] = (want.get(c), len(facets), gp)
    if len(found) == 2: break
say('Firsching realizations, exact hull (label -> census index, facets, points in general position):', found)
# 4. family: non-polytopal 3-spheres with non-degenerate maps of every degree (seeds 107236, 107427), d up to 18
for i, s in ((107236, '0012344321'), (107427, '0012344231')):
    F = [tuple(sorted(f)) for f in L[i]]; col = [int(c) for c in s]
    eps = orient(F); sv = signed(F, eps, col); d0 = degrees(F, eps, col)[0]; sg = 1 if d0 > 0 else -1
    G, c = subdivide(F, col, next(f for f in F if sv[f] == sg)); d, nd = check(G, c, True)
    row = [f'd={d}:V={len(c)}']
    while True:
        d, nd = check(F, col, True)
        eps = orient(F); sv = signed(F, eps, col); sgn = 1 if degrees(F, eps, col)[0] >= 0 else -1
        mino = sum(1 for f in F if sv[f] == -sgn)
        row.append(f'd={d}:V={len(col)}(min {mino})')
        if d >= 18: break
        F, col, how = plus_one(F, col)
    say(f'family from #{i}:', ' '.join(row))
# 5. neighbourly spheres: exactly the 10-vertex spheres with 35 facets
say('10-vertex spheres with 35 facets:', sum(1 for F in L if len(F) == 35), '| max facets:', max(len(F) for F in L))
open('notecheck.log', 'w').write('\n'.join(out) + '\n')
