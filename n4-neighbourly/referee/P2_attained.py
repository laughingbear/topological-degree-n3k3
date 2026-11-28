"""Are the P2 values attained on the cyclic polytope?  Exact degree of the maps in the authors' public repository
(n4-bounds/data/cyclic_systems.json: A on the moment curve, C integer) -- their data, referee's arithmetic."""
import sys, json, itertools, random
sys.path.insert(0, '/home/claude/referee')
from lib import *
d = json.load(open('/home/claude/n3repo/n4-bounds/data/cyclic_systems.json'))
out = {}
for V in (9, 10, 11, 12, 13):
    e = d[str(V)]; A = e['A']
    def gale(S):
        S = set(S)
        return all(not (i not in S and j not in S and sum(1 for x in S if i < x < j) % 2) for i in range(V) for j in range(i + 1, V))
    Fc = norm([S for S in itertools.combinations(range(V), 4) if gale(S)])
    # exact hull of the points A in the file
    F = []
    for S in itertools.combinations(range(len(A)), 4):
        sg = {sgn(det4(*([[A[S[i]][j] - A[S[0]][j] for j in range(4)] for i in range(1, 4)] + [[A[x][j] - A[S[0]][j] for j in range(4)]]))) for x in range(len(A)) if x not in S}
        assert 0 not in sg
        if len(sg) == 1: F.append(S)
    F = norm(F)
    same = (F == Fc)
    C = [[e['C'][i][v] for i in range(4)] for v in range(len(A))]
    o = orient(F); rng = random.Random(V); vals = set(); got = 0
    while got < 10:
        r = nk(F, o, C, rand_u(rng, -10**7, 10**7))
        if r is not None: vals.add(r); got += 1
    out[V] = {'N_points': len(A), 'f': fvector(F), 'boundary_is_C(V,4)_same_labels': same, 'minors_nonzero': all_minors_nonzero(C), 'nk': sorted(vals), 'deg_in_file': e['deg']}
    print(V, out[V])
json.dump(out, open('/home/claude/referee/out_P2_attained.json', 'w'), indent=1)
