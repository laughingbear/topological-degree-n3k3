# Validate the referee encoder my9.py against real configurations, and compare col9.py's GP clauses / sink literals with it
# semantically (brute force over the 2^6 sign patterns of each relation).
import sys, random, itertools
sys.path.insert(0, '/home/claude/review42/work/scripts')
import my9
from fractions import Fraction

def det4(m):
    # exact integer determinant (Laplace)
    if len(m) == 1: return m[0][0]
    return sum((-1) ** j * m[0][j] * det4([row[:j] + row[j + 1:] for row in m[1:]]) for j in range(len(m)))

def real_sig(pts):
    sig = {}
    for S in my9.SUBS:
        d = det4([list(pts[i]) for i in S])
        assert d != 0
        sig[my9.VID[S]] = 1 if d > 0 else -1
    return sig

random.seed(42)
# 1. real configurations: GP holds, the Plucker identity holds exactly, and the CNF with signs fixed is consistent
nreal = 0; gains = {}
for trial in range(300):
    pts = [tuple(random.randint(-50, 50) for _ in range(4)) for _ in range(9)]
    try: sig = real_sig(pts)
    except AssertionError: continue
    for rel in my9.gp_relations():
        a, b, x, y, z, w = rel
        D = lambda t: det4([list(pts[i]) for i in t])
        assert D((a,b,x,y))*D((a,b,z,w)) - D((a,b,x,z))*D((a,b,y,w)) + D((a,b,x,w))*D((a,b,y,z)) == 0
        assert my9.gp_ok(sig, rel)
    g = my9.gain(sig); gains[g] = gains.get(g, 0) + 1; nreal += 1
    if trial < 40:
        # clause-level check of the Builder GP + sinks with all aux vars set by their definitions
        B = my9.Builder(); B.gp(); sp, sm = B.sinks()
        val = dict(sig)
        # aux vars are defined in creation order by full Tseitin; evaluate by unit propagation-free recomputation:
        # recompute each aux from its defining clauses: simple fixpoint
        lits_true = lambda l: (val.get(abs(l)) == (1 if l > 0 else -1))
        changed = True
        while changed:
            changed = False
            for c in B.cl:
                unk = [l for l in c if abs(l) not in val]
                if any(lits_true(l) for l in c if abs(l) in val): continue
                if len(unk) == 1:
                    l = unk[0]; val[abs(l)] = 1 if l > 0 else -1; changed = True
        assert all(any(lits_true(l) for l in c) for c in B.cl), "real config violates own CNF"
        for r in range(5):
            s = my9.sink_sign(sig, r + 1)
            assert (val[sp[r]] == 1) == (s == 1) and (val[sm[r]] == 1) == (s == -1)
print("real configurations:", nreal, "all GP relations hold exactly + own CNF satisfied; gain distribution", sorted(gains.items()))

# 2. semantic comparison with col9.py (project code; read-only import)
sys.path.insert(0, '/home/claude/review42/docs/p496work/src')
import col9
lexS = list(itertools.combinations(range(9), 4))
assert col9.SETS == lexS
p2m = {i + 1: my9.VID[S] for i, S in enumerate(lexS)}   # project var -> my var
cl9, nrel = col9.gp_clauses()
assert nrel == 1260 and len(cl9) == 1260 * 16
# group col9 clauses by relation (16 consecutive clauses each)
myrels = list(my9.gp_relations()); assert len(myrels) == 1260
bad = 0
for k, rel in enumerate(myrels):
    block = cl9[16 * k:16 * k + 16]
    vs = sorted({p2m[abs(l)] for c in block for l in c})
    a, b, x, y, z, w = rel
    myvs = sorted({abs(my9.L(t)) for t in [(a,b,x,y),(a,b,z,w),(a,b,x,z),(a,b,y,w),(a,b,x,w),(a,b,y,z)]})
    if vs != myvs: bad += 1; continue
    for bits in itertools.product((1, -1), repeat=6):
        sig = dict(zip(vs, bits))
        theirs = all(any(sig[p2m[abs(l)]] == (1 if l > 0 else -1) for l in c) for c in block)
        if theirs != my9.gp_ok(sig, rel): bad += 1; break
print("col9 GP relations vs own: 1260 relations compared over all 64 sign patterns each; mismatches:", bad)
# sink literals
for r in range(1, 6):
    g, subs = col9.sink_lits(r)
    G = (r, r + 1, 7, 8)
    mine = [my9.L(G)] + [my9.L(tuple(G[:i]) + (0,) + tuple(G[i + 1:])) for i in range(4)]
    theirs = [(1 if l > 0 else -1) * p2m[abs(l)] for l in [g] + subs]
    assert mine == theirs, (r, mine, theirs)
print("col9 sink literals == own sink literals for r = 1..5")
# gain_of vs own gain on random sign maps (not GP; pure function check)
for _ in range(20000):
    sig = {v: random.choice((1, -1)) for v in range(1, 127)}
    proj = {i + 1: sig[p2m[i + 1]] for i in range(126)}
    assert col9.gain_of(proj) == my9.gain(sig)
print("col9.gain_of == own gain on 20000 random sign maps")
# HV/JV/KV
assert [lexS[v - 1] for v in col9.HV] == [S for S in lexS if max(S) <= 6]
print("HV = lex 4-subsets of 0..6")
