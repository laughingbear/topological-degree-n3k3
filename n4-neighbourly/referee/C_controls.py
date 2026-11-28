"""Positive controls for the encoder (rule 4): with the chirotope fixed to that of a real integer map whose degree
was computed exactly from the definition, the encoder must say SAT for d = deg and UNSAT for every other d.
Also: the GP identity itself is tested on random integer matrices (exact)."""
import sys, json, random, itertools, time
sys.path.insert(0, '/home/claude/referee')
from lib import *
from sat import Enc, gp_clauses, perm_sign

rng = random.Random(4242)
# --- 0. the three-term GP identity, exactly, on random matrices (checks the sign bookkeeping of sat.gp_clauses)
for _ in range(20):
    V = 8
    C = [[rng.randint(-50, 50) for _ in range(4)] for _ in range(V)]
    for sg in itertools.combinations(range(V), 2):
        rest = [x for x in range(V) if x not in sg]
        for a, b, c, d in itertools.combinations(rest, 4):
            D = lambda *t: det4(*[C[x] for x in t])
            p, q = sg
            assert D(p, q, a, b) * D(p, q, c, d) - D(p, q, a, c) * D(p, q, b, d) + D(p, q, a, d) * D(p, q, b, c) == 0
print('GP identity exact on random matrices: ok')

S = load('data/spheres.json')
N10 = load('data/neighbourly_10.json')
ctrl = []
def control(label, V, F, C, solver='cadical153', drange=None):
    F = norm(F)
    o = orient(F)
    u = rand_u(rng)
    n = nk(F, o, C, u)
    while n is None:
        u = rand_u(rng); n = nk(F, o, C, u)
    deg = n[0]
    e = Enc(V, F, solver=solver)
    chi = e.chi_of_map(C)
    res = {}
    dr = drange or range(-12, 13)
    for d in dr:
        res[d] = e.ask(d, link=True, fixed_chi=chi)
    res_nl = {d: e.ask(d, link=False, fixed_chi=chi) for d in dr}
    e.close()
    sat = [d for d in dr if res[d] == 'sat']; sat_nl = [d for d in dr if res_nl[d] == 'sat']
    ok = (sat == [deg] and sat_nl == [deg])
    ctrl.append({'label': label, 'V': V, 'deg_exact': deg, 'sat_degrees_link': sat, 'sat_degrees_nolink': sat_nl, 'ok': ok, 'solver': solver})
    print(label, 'exact deg', deg, 'SAT at', sat, 'nolink SAT at', sat_nl, 'OK' if ok else '*** CONTROL FAILED ***', flush=True)
    return ok

t0 = time.time()
allok = True
# certificates
for name, idx in [('sphere73_deg8_X4', 73), ('sphere943_deg8_X4', 943), ('sphere74_deg8_X3', 74)]:
    d = load('certificates/%s.json' % name)
    for solver in ('cadical153', 'glucose4', 'minisat22'):
        allok &= control('certificate ' + name, 10, d['facets'], d['C'], solver)
    # reflected map: degree must be -8
    Cm = [[-r[0]] + r[1:] for r in d['C']]
    allok &= control('certificate ' + name + ' reflected', 10, d['facets'], Cm)
# polytope files: boundary of conv(A), coefficient matrix C (columns)
def hull_facets(A):
    n = len(A); out = []
    for S in itertools.combinations(range(n), 4):
        sg = set()
        for x in range(n):
            if x in S: continue
            M = [[A[S[i]][j] - A[S[0]][j] for j in range(4)] for i in range(1, 4)] + [[A[x][j] - A[S[0]][j] for j in range(4)]]
            sg.add(sgn(det4(*M)))
        assert 0 not in sg, 'non-simplicial / degenerate'
        if len(sg) == 1:
            out.append(S)
    return out
for f in ('polytope_N10_deg8', 'polytope_N12_deg11', 'polytope_N14_deg16'):
    d = load('data/%s.json' % f)
    A = d['A']; Cc = d['C']; V = len(A)
    C = [[Cc[i][v] for i in range(4)] for v in range(V)]
    F = hull_facets(A)
    allok &= control('polytope ' + f, V, F, C, drange=range(-18, 19))
# random maps on assorted spheres
tests = [(5, S['5'][0]), (6, S['6'][0]), (6, S['6'][1]), (7, S['7'][2]), (8, S['8'][7]), (8, S['8'][30]),
         (9, S['9'][5]), (9, S['9'][640]), (9, S['9'][1290]), (10, N10[0]), (10, N10[73]), (10, N10[1234]), (10, N10[3539]),
         (10, load('data/sphere_deg9.json')['facets'])]
for V, F in tests:
    for t in range(4):
        if t % 2 == 0:
            C = rand_map(V, rng)
        else:
            base = [[rng.randint(-9, 9) for _ in range(4)] for _ in range(3)]
            while True:
                C = [[rng.choice([1, -1]) * 20 * b[i] + rng.randint(-25, 25) for i in range(4)] for b in (rng.choice(base) for _ in range(V))]
                if all_minors_nonzero(C): break
        allok &= control('random map V=%d E=%d' % (V, fvector(norm(F))[1]), V, F, C, drange=range(-6, 7))
print('controls:', len(ctrl), 'all ok:', allok, 'time %.1fs' % (time.time() - t0))
json.dump(ctrl, open('/home/claude/referee/out_C_controls.json', 'w'), indent=1)
