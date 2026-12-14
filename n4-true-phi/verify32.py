"""verify32.py -- reruns the exact checks behind the thirty-second addendum (n4-true-phi) that need no LP solver.
Python 3 only (fractions); a few seconds.  Run from this folder:  python3 verify32.py
  1. For every path in data/ (exact rational coordinates): every 3x3 minor is nonzero (generic), and the number U of crossing pairs is
     as stated (k = 6 kill: 37; k = 7 game-2: 53; k = 8 game-2: 68; k = 9 game-3: 86; k = 9 kill: as printed).
  2. The batch-15 referee's Gordan certificate for the k = 6 path (data/certs_k6.json): on its support of crossing pairs, the signed
     dependence vectors iota_p * alpha_p have a 1-dimensional rational null space spanned by a strictly positive vector.  So the pattern
     eta = iota on all 37 crossing pairs is not realisable by heights, and Phi_true <= U - 2 = 35 on that path (Lemma 32.4a with m = 0).
     (Phi_true = 21 exactly, the game values and Phi_P from both sides are rerun by the referees' own code in referee/*.zip.)
Conventions (as in the batch-15 referee's lib15.py): pair (i, j), 1 <= i, j >= i+2, uses labels (i-1, i, j-1, j); with a, b, c, d those
vectors, dep = (det(b,c,d), -det(a,c,d), det(a,b,d), -det(a,b,c)); the pair crosses iff dep has one strict sign sigma; alpha = sigma*dep,
iota = -sigma.  A height pattern s is realisable iff there is h with s_p * (alpha_p . h) > 0 for every crossing pair p; by Gordan's lemma it
is not iff some nonzero lambda >= 0 has sum_p lambda_p s_p alpha_p = 0.
"""
import os, json, itertools
from fractions import Fraction as Fr
H = os.path.dirname(os.path.abspath(__file__)); ok = True

def report(name, cond, detail=''):
    global ok
    ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + name + (('  ' + detail) if detail else ''), flush=True)

def det3(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])

def to_fr(x): return Fr(x) if isinstance(x, str) else Fr(float(x))

def load(fn, idx=0):
    d = json.load(open(os.path.join(H, 'data', fn)))
    if 'certs' in d: d = d['certs'][idx]
    return [tuple(to_fr(x) for x in p) for p in d['g']], d

def crossing_pairs(G):
    N = len(G); out = []
    for i in range(1, N):
        for j in range(i + 2, N):
            lab = (i - 1, i, j - 1, j); a, b, c, d = (G[x] for x in lab)
            dep = (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))
            assert all(x != 0 for x in dep)
            if all(x > 0 for x in dep) or all(x < 0 for x in dep):
                sg = 1 if dep[0] > 0 else -1
                out.append(((i, j), {l: sg * x for l, x in zip(lab, dep)}, -sg))
    return out

def generic(G):
    return all(det3(G[a], G[b], G[c]) != 0 for a, b, c in itertools.combinations(range(len(G)), 3))

def nullspace(cols, nrows):
    m = len(cols); M = [[cols[q][r] for q in range(m)] for r in range(nrows)]; piv = []; r = 0
    for c in range(m):
        p = next((x for x in range(r, nrows) if M[x][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; iv = 1 / M[r][c]; M[r] = [x * iv for x in M[r]]
        for x in range(nrows):
            if x != r and M[x][c] != 0:
                f = M[x][c]; M[x] = [y - f * z for y, z in zip(M[x], M[r])]
        piv.append(c); r += 1
        if r == nrows: break
    out = []
    for fc in [c for c in range(m) if c not in piv]:
        v = [Fr(0)] * m; v[fc] = Fr(1)
        for x, pc in enumerate(piv): v[pc] = -M[x][fc]
        out.append(v)
    return out

# 1. the paths
PATHS = [('kill_k6.json', 6, 37), ('game2_k7.json', 7, 53), ('game2_k8.json', 8, 68), ('game3_k9.json', 9, 86), ('kill_k9.json', 9, None)]
store = {}
for fn, k, Uexp in PATHS:
    G, d = load(fn); P = crossing_pairs(G); store[fn] = (G, P)
    report('1 %s: N = %d, generic, U = %d' % (fn, len(G), len(P)), len(G) == 2 * k + 2 and generic(G) and (Uexp is None or len(P) == Uexp),
           'k = %d, k^2 = %d' % (k, k * k))

# 2. Gordan certificate for eta = iota on the k = 6 path
G, P = store['kill_k6.json']; C = json.load(open(os.path.join(H, 'data', 'certs_k6.json')))
flips, S = C['nodes'][0]; N = len(G)
s = [io for (_, _, io) in P]
for p in flips: s[p] = -s[p]
cols = [[s[p] * P[p][1].get(r, Fr(0)) for r in range(N)] for p in S]
ns = nullspace(cols, N)
good = len(ns) == 1 and (all(x > 0 for x in ns[0]) or all(x < 0 for x in ns[0]))
report('2 k = 6 path: eta = iota (%d flips) is unrealisable (support of %d pairs, positive 1-dim null space)' % (len(flips), len(S)),
       good and len(flips) == 0 and len(P) == 37, 'so Phi_true <= %d - 2 = %d < 36 = k^2' % (len(P), len(P) - 2))
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
