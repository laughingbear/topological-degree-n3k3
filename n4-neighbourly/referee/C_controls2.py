"""More positive controls: (a) high-degree maps from the authors' public repository (degree recomputed exactly here),
(b) 400 random integer maps on random spheres from all lists.  Chirotope fixed to the real one; the encoder must be
SAT exactly at the exact degree, with and without the link bound."""
import sys, json, random, itertools, time
sys.path.insert(0, '/home/claude/referee')
from lib import *
from sat import Enc
rng = random.Random(99)
REPO = '/home/claude/n3repo/'
res = []
def control(label, V, F, C, dr):
    F = norm(F); o = orient(F)
    vals = set(); got = 0
    while got < 3:
        r = nk(F, o, C, rand_u(rng, -10**6, 10**6))
        if r is not None: vals.add(r); got += 1
    assert len(vals) == 1
    deg = vals.pop()[0]
    e = Enc(V, F); chi = e.chi_of_map(C)
    sat = [d for d in dr if e.ask(d, True, fixed_chi=chi) == 'sat']; satn = [d for d in dr if e.ask(d, False, fixed_chi=chi) == 'sat']
    e.close()
    ok = sat == [deg] and satn == [deg]
    res.append({'label': label, 'deg_exact': deg, 'sat_link': sat, 'sat_nolink': satn, 'ok': ok})
    return ok, deg
m = json.load(open(REPO + 'n4-bounds/data/examples/v10/vertexmap_deg9_nonpolytopal.json'))
ok, d = control('deg-9 map on spheres10 #101272', 10, load('data/sphere_deg9.json')['facets'], [[m['C'][i][v] for i in range(4)] for v in range(10)], range(-12, 13)); print('deg9', ok, d)
R = load('data/record_spheres_V12_V14.json')
ok, d = control('V12 record', 12, R['V12_deg13_facets'], json.load(open(REPO + 'n4-records/certs/V12_deg13.json'))['C_int'], range(-20, 21)); print('V12', ok, d)
ok, d = control('V14 record', 14, R['V14_deg17_facets'], json.load(open(REPO + 'n4-records/certs/V14_deg17.json'))['C_int'], range(-20, 21)); print('V14', ok, d)
cs = json.load(open(REPO + 'n4-bounds/data/cyclic_systems.json'))
for V in (9, 11, 13):
    def gale(S):
        S = set(S)
        return all(not (i not in S and j not in S and sum(1 for x in S if i < x < j) % 2) for i in range(V) for j in range(i + 1, V))
    F = [S for S in itertools.combinations(range(V), 4) if gale(S)]
    C = [[cs[str(V)]['C'][i][v] for i in range(4)] for v in range(V)]
    ok, d = control('cyclic C(%d,4) repo map' % V, V, F, C, range(-18, 19)); print('cyclic', V, ok, d)
S = load('data/spheres.json'); N10 = load('data/neighbourly_10.json'); S10 = load('data/spheres10.json.gz')
pool = [(V, F) for V in range(5, 10) for F in S[str(V)]] 
t0 = time.time(); nok = 0; degs = {}
for t in range(400):
    if t % 4 == 0: V, F = 10, rng.choice(N10)
    elif t % 4 == 1: V, F = 10, rng.choice(S10)
    else: V, F = rng.choice(pool)
    if t % 2:
        C = rand_map(V, rng, -9, 9)
    else:
        base = [[rng.randint(-9, 9) for _ in range(4)] for _ in range(3)]
        while True:
            C = [[rng.choice([1, -1]) * 20 * b[i] + rng.randint(-25, 25) for i in range(4)] for b in (rng.choice(base) for _ in range(V))]
            if all_minors_nonzero(C): break
    ok, d = control('random %d' % t, V, F, C, range(-7, 8)); nok += ok; degs[d] = degs.get(d, 0) + 1
print('random controls ok', nok, 'of 400; exact degrees seen', dict(sorted(degs.items())), '%.0fs' % (time.time() - t0))
print('ALL OK:', all(r['ok'] for r in res), len(res))
json.dump(res, open('/home/claude/referee/out_C_controls2.json', 'w'), indent=1)
