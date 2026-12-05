# t1_conventions.py -- Task 1 checks on the bundle's tp.py (path given as argv[1]) against the referee's reading.
#  (A) tp's (R) and GP clauses hold on real acyclic chirotopes (random points (1, x), x in R^3); they are the right relations in tp's sign convention.
#  (B) tp's GP clause set of a window is invariant, as a set, under reorienting any single point in the CODE's convention (var -> -var on 4-sets containing d);
#      tp's (R) clause set is NOT (so T' really is needed).
#  (C) tp's twist: lit(T, N) == tsign(T) * (-1)^|T & N| * var  for random T, N (b), and slots read only the four brackets.
#  (D) tp's clause sets == referee's clause sets (as sets of forbidden patterns) for T(U), T'(A), T''(B; D), small V.
#  (E) cyclic shift = relabelling + reorientation: checks the maximum is shift-invariant claim structurally (clause-set isomorphism).
import sys, os, itertools, random, importlib.util
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_enc as RE
def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
base = sys.argv[1]
tp = load(os.path.join(base, 'reviewed_base', 'tp.py'), 'tp_base')
rng = random.Random(1); nprng = np.random.default_rng(1)
def canon(clauses, vid):
    """clause set as frozensets of (4-set, sign) -- variable numbering independent"""
    inv = {v: (tuple(sorted(S)) if not isinstance(S, tuple) else S) for S, v in vid.items()}
    return set(frozenset((inv[abs(l)], 1 if l > 0 else -1) for l in c) for c in clauses)
ok = True
# (A)
for trial in range(200):
    V = 9; pts = np.hstack([np.ones((V, 1)), nprng.normal(size=(V, 3))])
    chi = {}
    for S in itertools.combinations(range(V), 4): chi[S] = 1 if np.linalg.det(pts[list(S)]) > 0 else -1
    E = tp.Enc(V, (0, 1, 2)); E.relations(range(V), meetU=False)
    val = {v: chi[S] for S, v in E.vid.items()}
    bad = sum(1 for c in E.cl if not any((val[abs(l)] > 0) == (l > 0) for l in c))
    ER = RE.Ref(V)
    for Q in itertools.combinations(range(V), 5): ER.R(Q)
    for six in itertools.combinations(range(V), 6):
        for pr in itertools.combinations(six, 2): ER.GP(six, pr)
    valr = {v: chi[tuple(sorted(S))] for S, v in ER.vid.items()}
    badr = sum(1 for c in ER.hard if not any((valr[abs(l)] > 0) == (l > 0) for l in c))
    if bad or badr: ok = False; print('A FAIL', trial, bad, badr); break
    if trial == 0:
        same = canon(E.cl, E.vid) == canon(ER.hard, ER.vid); print('A: full-family clause sets tp == referee (V=9):', same, len(E.cl), len(ER.hard)); ok &= same
print('A: 200 random real acyclic chirotopes (V=9) satisfy every (R) and GP clause of tp and of the referee encoder:', ok)
# (B)
V = 13; U = (0, 1, 2)
E = tp.Enc(V, U); E.add_R = lambda Q: None
for j in range(V): E.relations(set(tp.fixed(V, U)) | {j, (j + 1) % V})
gp = canon(E.cl, E.vid)
def reorient(cs, d): return set(frozenset((S, -s if d in S else s) for S, s in c) for c in cs)
invGP = all(reorient(gp, d) == gp for d in range(V))
E2 = tp.Enc(V, U); E2.relations(range(V), gp=False); rr = canon(E2.cl, E2.vid)
invR = [reorient(rr, d) == rr for d in range(V)]
print('B: GP clause set invariant under reorienting each single point (code convention):', invGP, '| (R) clause set invariant:', any(invR), '(must be False)')
ok &= invGP and not any(invR)
# per-relation version: each GP relation (16 clauses of one six-set + pair) maps to itself
E3 = tp.Enc(9, (0,)); per = True
for six in itertools.combinations(range(9), 6):
    for pr in itertools.combinations(six, 2):
        n0 = len(E3.cl); E3.add_GP(six, pr); blk = canon(E3.cl[n0:], E3.vid)
        if len(blk) != 16 or any(reorient(blk, d) != blk for d in range(9)): per = False
print('B: every single GP relation (16 forbidden patterns) is itself reorientation-invariant, V=9 all six-sets and pairs:', per); ok &= per
# (C)
c_ok = True
E = tp.Enc(15, (3, 4, 9, 0))
for _ in range(2000):
    T = tuple(rng.sample(range(15), 4)); N = tuple(rng.sample(range(15), rng.randrange(0, 6)))
    want = tp.tsign(T) * (-1) ** len(set(T) & set(N)) * E.var(T)
    c_ok &= (E.lit(T, N) == want) and (RE.perm_parity(T) == tp.tsign(T))
print('C: tp.lit(T, N) == tsign(T) * (-1)^|T&N| * var(sorted T), and tsign == cycle parity (2000 random):', c_ok); ok &= c_ok
# slot semantics by evaluation: random chi, tp slot clauses force p/m to the referee's evaluated value
from pysat.solvers import Solver
s_ok = True
for V, order in ((11, (0, 1, 5)), (13, (4, 5, 6, 10)), (11, (10, 0, 1, 5)), (9, (8, 0, 4))):
    E = tp.Enc(V, order)
    for (u, j) in E.terms(): E.slot(u, j)
    for _ in range(20):
        chi = {S: rng.choice((1, -1)) for S in itertools.combinations(range(V), 4)}
        with Solver(name='glucose4', bootstrap_with=E.cl) as S:
            assert S.solve(assumptions=[v * chi[T] for T, v in E.vid.items()]); mdl = set(l for l in S.get_model() if l > 0)
        tot = sum((p in mdl) - (m in mdl) for (p, m) in E.slots.values())
        chif = {frozenset(S): v for S, v in chi.items()}
        s_ok &= tot == RE.eval_S(V, order, chif)
print('C: tp slot sum == referee explicit evaluation of S on random chi (4 shapes incl. wrap-around, 20 chi each):', s_ok); ok &= s_ok
# (D) families
gl = load(os.path.join(base, 'gluing', 'tp.py'), 'tp_gl'); df = load(os.path.join(base, 'defect', 'tp.py'), 'tp_df'); d_ok = True
for V, U in ((9, (0, 1, 2)), (11, (0, 1, 2, 3)), (11, (0, 1, 5)), (13, (0, 1, 2, 6, 7)), (11, (10, 0, 4, 5))):
    E = tp.build(V, U, 'transfer'); Er = RE.Ref(V); Er.family_T(U)
    a = canon([c for c in E.cl[:len(E.cl) - 10 * len(E.terms())]], E.vid)      # strip the 10 clauses per slot appended last
    d_ok &= a == canon(Er.hard, Er.vid)
    os.environ['RINF'] = '1'; E = gl.build(V, U, 'transfer'); os.environ.pop('RINF'); Er = RE.Ref(V); Er.family_Tprime(U)
    a = canon([c for c in E.cl[:len(E.cl) - 10 * len(E.terms())]], E.vid); d_ok &= a == canon(Er.hard, Er.vid)
    E0 = gl.build(V, U, 'transfer'); Eb = tp.build(V, U, 'transfer'); d_ok &= E0.cl == Eb.cl                                   # RINF unset: identical to base
    F = set(tp.fixed(V, U)); arc = [p for p in range(V) if p not in F]
    for D in ([arc[0]], [arc[1], arc[2]], [arc[-1]], arc[:3]):
        df.DROP = set(D); E = df.build(V, U, 'transfer'); df.DROP = set(); Er = RE.Ref(V); Er.family_T(U, drop=D)
        a = canon([c for c in E.cl[:len(E.cl) - 10 * len(E.terms())]], E.vid); d_ok &= a == canon(Er.hard, Er.vid)
print('D: clause sets tp == referee for T(U), T\'(A) [RINF=1], T\'\'(B;D) [DROP]; gluing/tp.py without RINF == base:', d_ok); ok &= d_ok
# (E) shift: relation family of U+1 == image of family of U under x -> x+1 followed by reorienting the point V-1 -> 0 ... as clause sets
e_ok = True
for V, U in ((11, (0, 1, 2)), (11, (9, 10, 0)), (13, (0, 1, 2, 3))):
    for fam in ('T', 'Tp'):
        A = RE.Ref(V); (A.family_T if fam == 'T' else A.family_Tprime)(U)
        U2 = tuple((u + 1) % V for u in U); B = RE.Ref(V); (B.family_T if fam == 'T' else B.family_Tprime)(U2)
        ca = canon(A.hard, {tuple(sorted(S)): v for S, v in A.vid.items()}); cb = canon(B.hard, {tuple(sorted(S)): v for S, v in B.vid.items()})
        img = set(frozenset((tuple(sorted((x + 1) % V for x in S)), (-s if (V - 1) in S else s)) for S, s in c) for c in ca)
        e_ok &= img == cb
print('E: family(U+1) == shift of family(U) composed with reorientation of the point crossing the seam (T and T\'):', e_ok); ok &= e_ok
print('ALL OK' if ok else 'SOME CHECK FAILED')
