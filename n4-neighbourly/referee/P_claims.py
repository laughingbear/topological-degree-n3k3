"""Claim P.  P1: polytope types (own exact hull), P2: cyclic polytopes C(V,4), P3: record spheres.
Every degree from 0 to the trivial bound T+1 is asked, with and without the link bound; every answer recorded.
'Attained' statements are checked exactly on the maps in the authors' public repository (their data, my arithmetic)."""
import sys, json, itertools, time, random
sys.path.insert(0, '/home/claude/referee')
from lib import *
from sat import Enc

REPO = '/home/claude/n3repo/'
out = []


def hull_facets(A):
    n = len(A); res = []
    for S in itertools.combinations(range(n), 4):
        sg = set()
        for x in range(n):
            if x in S: continue
            M = [[A[S[i]][j] - A[S[0]][j] for j in range(4)] for i in range(1, 4)] + [[A[x][j] - A[S[0]][j] for j in range(4)]]
            sg.add(sgn(det4(*M)))
        if 0 in sg:
            return None      # five points on a hyperplane: not in general position
        if len(sg) == 1:
            res.append(S)
    return res


def exact_degree(F, C):
    """n_k from the definition at 8 generic u; must agree"""
    o = orient(F); rng = random.Random(1); vals = set(); got = 0
    while got < 8:
        r = nk(F, o, C, rand_u(rng))
        if r is not None:
            vals.add(r); got += 1
    assert len(vals) == 1
    return vals.pop()


def sweep(label, V, F, claim_sat, claim_unsat, attained=None):
    F = norm(F)
    t0 = time.time()
    sphere = is_closed_pm_with_sphere_links(F, V)
    sh = find_shelling(F, rng=random.Random(3))
    shell_ok = sh is not None and verify_shelling(sh)
    e = Enc(V, F)
    T = min(sum(1 for G in F if v not in G) for v in range(V))
    link = {}; nolink = {}
    for d in range(T + 1, -1, -1):
        link[d] = e.ask(d, True); nolink[d] = e.ask(d, False)
    e.close()
    satl = [d for d in link if link[d] == 'sat']; satn = [d for d in nolink if nolink[d] == 'sat']
    r = {'label': label, 'V': V, 'f': fvector(F), 'closed_pm_sphere_links': sphere, 'shelling_verified': shell_ok, 'T': T,
         'sat_degrees_link': sorted(satl), 'sat_degrees_nolink': sorted(satn),
         'answers_link': link, 'answers_nolink': nolink,
         'claim': {'sat': claim_sat, 'unsat': claim_unsat},
         'claim_holds_link': link[claim_sat] == 'sat' and link[claim_unsat] == 'unsat',
         'all_degrees_above_claim_unsat_link': all(link[d].startswith('unsat') for d in link if d >= claim_unsat),
         'all_degrees_above_claim_unsat_nolink': all(nolink[d].startswith('unsat') for d in nolink if d >= claim_unsat),
         'attained_exact': attained, 'time': round(time.time() - t0, 1)}
    out.append(r)
    print(json.dumps({k: v for k, v in r.items() if not k.startswith('answers')}), flush=True)
    json.dump(out, open('/home/claude/referee/out_P_claims.json', 'w'), indent=1)


which = sys.argv[1:] or ['P1', 'P2', 'P3']
if 'P1' in which:
    for f, ds, du, fexp in (('polytope_N10_deg8', 8, 9, (10, 39, 58, 29)), ('polytope_N12_deg11', 11, 12, (12, 60, 96, 48)),
                            ('polytope_N14_deg16', 16, 17, (14, 70, 112, 56))):
        d = load('data/%s.json' % f)
        A = d['A']; V = len(A)
        F = hull_facets(A)
        assert F is not None and fvector(norm(F)) == fexp, (f, F and fvector(norm(F)))
        C = [[d['C'][i][v] for i in range(4)] for v in range(V)]
        n = exact_degree(norm(F), C)
        sweep('P1 ' + f, V, F, ds, du, attained={'minors_nonzero': all_minors_nonzero(C), 'nk': n})

if 'P2' in which:
    for V, dmax in ((9, 6), (10, 6), (11, 10), (12, 10), (13, 15)):
        # Gale evenness: S is a facet of C(V,4) iff every maximal block of consecutive elements of S not containing
        # 0 or V-1 has even length
        def gale(S):
            S = set(S)
            for i in range(V):
                for j in range(i + 1, V):
                    if i not in S and j not in S and sum(1 for x in S if i < x < j) % 2 == 1:
                        return False
            return True
        F = [S for S in itertools.combinations(range(V), 4) if gale(S)]
        # cross-check with an exact hull of points on the moment curve
        H = hull_facets([[t, t ** 2, t ** 3, t ** 4] for t in range(1, V + 1)])
        assert norm(F) == norm(H)
        sweep('P2 cyclic C(%d,4)' % V, V, F, dmax, dmax + 1)

if 'P3' in which:
    d9 = load('data/sphere_deg9.json')
    m = json.load(open(REPO + 'n4-bounds/data/examples/v10/vertexmap_deg9_nonpolytopal.json'))
    F = norm(d9['facets'])
    same = norm([x[0] for x in m['oriented_facets']]) == F
    C = [[m['C'][i][v] for i in range(4)] for v in range(10)]
    sweep('P3 sphere_deg9 (spheres10 #101272)', 10, F, 9, 10,
          attained={'repo_file_same_facets': same, 'minors_nonzero': all_minors_nonzero(C), 'nk': exact_degree(F, C)})
    R = load('data/record_spheres_V12_V14.json')
    for key, V, ds, du, cert in (('V12_deg13_facets', 12, 13, 14, 'n4-records/certs/V12_deg13.json'),
                                 ('V14_deg17_facets', 14, 17, 18, 'n4-records/certs/V14_deg17.json')):
        F = norm(R[key])
        c = json.load(open(REPO + cert))
        same = norm(c['facets']) == F
        C = c['C_int']
        sweep('P3 ' + key, V, F, ds, du,
              attained={'repo_file_same_facets': same, 'minors_nonzero': all_minors_nonzero(C), 'nk': exact_degree(F, C)})
