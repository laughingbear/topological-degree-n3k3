# S22 control: quotient face test on ALL triples must give exactly the triangles of the facet complex
import sys, itertools
sys.path.insert(0, '.')
import gridcheck as g
pts, order, funcs, half = g.parse(sys.argv[1])
P = [pts[l] for l in order]; n = len(P)
D = {S: g.det([P[i] for i in S]) for S in itertools.combinations(range(n), 5)}
def sdet(seq):
    s = sorted(seq); perm = [s.index(x) for x in seq]
    inv = sum(1 for a, b in itertools.combinations(range(5), 2) if perm[a] > perm[b])
    return -D[tuple(s)] if inv % 2 else D[tuple(s)]
def is_face(T):
    T = list(T); others = [i for i in range(n) if i not in T]
    for x in others:
        sg = {sdet(T + [x, y]) > 0 for y in others if y != x}
        if len(sg) == 1: return True
    return False
facets = [Q for Q in itertools.combinations(range(n), 4) if len({sdet(list(Q)+[x]) > 0 for x in range(n) if x not in Q}) == 1]
tris = {t for Q in facets for t in itertools.combinations(Q, 3)}
qt = {t for t in itertools.combinations(range(n), 3) if is_face(t)}
print("triples", n*(n-1)*(n-2)//6, "quotient-test faces", len(qt), "facet-complex triangles", len(tris), "equal", qt == tris)
# perturbation control: change one coordinate of one grid point a lot and count grid faces
