"""P411 (prereg 2026-12-12 11:53 PT): great-circle piercing identity test (Fable P409 suggestion (a)); own code.
For arc j and every arc i (|i-j| >= 2) piercing the plane of g_{j-1}, g_j: p = a g_{i-1} + b g_i = x g_{j-1} + y g_j (a, b > 0);
window A (x,y>0), N (x,y<0: the crossing pairs), W1 (x>0>y), W2 (x<0<y); o = sign(a h_{i-1} + b h_i - x h_{j-1} - y h_j);
d = sign det(g_{j-1}, g_j, g_i).  Q_{w,side} = sum d*o over the piercings in window w by arcs before (B) / after (F) j.
For each path and j: 200 random h; integer combinations of the 8 Q's that are constant in h (exact rational null space of the centred
sample matrix).  usage: python p411/circ411.py TAG SOURCE ...   SOURCE = thmC:k | p408:k:idx[,idx...] | p408all:k | rand:N:n:seed"""
import sys, os, json, math, itertools, collections
from fractions import Fraction as Fr
import numpy as np
TAG = sys.argv[1]
LOGF = open('p411/out/circ411_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p411/circ411.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
W = ['A', 'N', 'W1', 'W2']; NAMES = ['%s_%s' % (w, s) for s in 'BF' for w in W]
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def piercings(G, j):
    """list of (window index 0..3, side 0 before / 1 after, d, coefficient vector on h as dict label->coef)"""
    N = len(G); out = []; u, v = G[j - 1], G[j]
    for i in range(1, N):
        if abs(i - j) < 2: continue
        D0, D1 = det3(u, v, G[i - 1]), det3(u, v, G[i])
        assert D0 != 0 and D1 != 0
        if (D0 > 0) == (D1 > 0): continue
        a, b = (D1, -D0) if D1 > 0 else (-D1, D0)            # a, b > 0 and a D0 + b D1 = 0: p in the plane
        p = tuple(a * G[i - 1][t] + b * G[i][t] for t in range(3))
        # p = x u + y v: solve with the 2x2 system on the plane (use cross products)
        n = (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]); nn = sum(c * c for c in n)
        x = det3(p, v, n) / nn; y = det3(u, p, n) / nn
        assert x != 0 and y != 0
        w = 0 if (x > 0 and y > 0) else 1 if (x < 0 and y < 0) else 2 if x > 0 else 3
        d = 1 if D1 > 0 else -1
        coef = collections.defaultdict(Fr); coef[i - 1] += a; coef[i] += b; coef[j - 1] -= x; coef[j] -= y
        out.append((w, 0 if i < j else 1, d, dict(coef)))
    return out
def thmC_planar(k):
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    P = C[1:]; Gf = P @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]
    return [tuple(Fr(float(z)) for z in r) for r in Gf]
def nullspace_int(M):
    """integer basis of {c : M c = 0} (M rational, small) via sympy-free fraction elimination"""
    rows = [list(r) for r in M]; ncol = len(rows[0]) if rows else 8; piv = []; r = 0
    for c in range(ncol):
        p = next((x for x in range(r, len(rows)) if rows[x][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]; iv = 1 / rows[r][c]; rows[r] = [z * iv for z in rows[r]]
        for x in range(len(rows)):
            if x != r and rows[x][c] != 0: f = rows[x][c]; rows[x] = [a - f * b for a, b in zip(rows[x], rows[r])]
        piv.append(c); r += 1
        if r == len(rows): break
    basis = []
    for fc in [c for c in range(ncol) if c not in piv]:
        v = [Fr(0)] * ncol; v[fc] = Fr(1)
        for x, pc in enumerate(piv): v[pc] = -rows[x][fc]
        den = 1
        for z in v: den = den * z.denominator // math.gcd(den, z.denominator)
        basis.append([int(z * den) for z in v])
    return basis
def analyse(G, name, nh=200, rng=None):
    N = len(G); res = {}
    hs = [[Fr(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6) for _ in range(N)] for _ in range(nh)]
    for j in range(1, N):
        pc = piercings(G, j)
        if not pc: continue
        Q = []
        for h in hs:
            q = [0] * 8
            for w, side, d, coef in pc:
                val = sum(c * h[l] for l, c in coef.items()); assert val != 0
                q[side * 4 + w] += d * (1 if val > 0 else -1)
            Q.append(q)
        mean = [Fr(sum(r[c] for r in Q), len(Q)) for c in range(8)]
        cen = [[Fr(r[c]) - mean[c] for c in range(8)] for r in Q]
        # drop coordinates that are identically zero (no piercing of that kind): they are trivially invariant
        present = [c for c in range(8) if any(r[c] != 0 for r in Q) or any(pp[1] * 4 + pp[0] == c for pp in pc)]
        sub = [[r[c] for c in present] for r in cen]
        ns = nullspace_int(sub) if sub else []
        inv = []
        for v in ns:
            full = [0] * 8
            for c, z in zip(present, v): full[c] = z
            const = sum(Fr(full[c]) * mean[c] for c in range(8))
            inv.append((full, const))
        npier = collections.Counter(NAMES[pp[1] * 4 + pp[0]] for pp in pc)
        res[j] = dict(npier=dict(npier), inv=[(dict((NAMES[c], z) for c, z in enumerate(f) if z), str(cst)) for f, cst in inv],
                      ranges={NAMES[c]: (min(r[c] for r in Q), max(r[c] for r in Q)) for c in present})
    return res
import random
out = {}
rng = random.Random(411)
for src in sys.argv[2:]:
    parts = src.split(':')
    if parts[0] == 'thmC':
        paths = [('thmC_k%s' % parts[1], thmC_planar(int(parts[1])))]
    elif parts[0] in ('p408', 'p408all'):
        k = int(parts[1]); S = json.load(open('p408/out/samples408_k%d.json' % k))
        idx = range(len(S)) if parts[0] == 'p408all' else [int(x) for x in parts[2].split(',')]
        paths = [('p408_k%d_#%d' % (k, n), [tuple(Fr(float.fromhex(z)) for z in row) for row in S[n]['g']]) for n in idx]
    elif parts[0] == 'rand':
        N, n, seed = int(parts[1]), int(parts[2]), int(parts[3]); g = np.random.default_rng(seed)
        paths = [('rand_N%d_%d' % (N, q), [tuple(Fr(float(z)) for z in r) for r in g.normal(size=(N, 3))]) for q in range(n)]
    for name, G in paths:
        try: r = analyse(G, name, rng=rng)
        except AssertionError as e: log('%s: skipped (non-generic: %s)' % (name, e)); continue
        out[name] = r
        invs = collections.Counter()
        for j, rr in r.items():
            for f, cst in rr['inv']: invs[(tuple(sorted(f.items())), cst)] += 1
        involvesN = sum(c for (f, cst), c in invs.items() if any(k_.startswith('N_') for k_, _ in f))
        log('%s: arcs with piercings %d; invariant combinations found (over all j): %d distinct; involving an N window: %d'
            % (name, len(r), len(invs), involvesN))
        for (f, cst), c in sorted(invs.items(), key=lambda t: -t[1])[:6]:
            log('     x%d  %s = %s' % (c, ' + '.join('%d*%s' % (z, n_) for n_, z in f), cst))
json.dump(out, open('p411/out/circ411_%s.json' % TAG, 'w'))
