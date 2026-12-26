# B248 exact checker (own program). Fractions only.
# Strict face {u,v,w} of the cone over S: a linear functional eta with eta.s >= 0 on S,
# = 0 exactly on u, v, w (and u, v, w independent).
from fractions import Fraction as F
import random, itertools, sys

def nullspace(rows, n=5):
    M = [list(map(F, r)) for r in rows]
    piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]; M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        v = [F(0)] * n; v[fc] = F(1)
        for i, pc in enumerate(piv): v[pc] = -M[i][fc]
        basis.append(v)
    return basis

dot = lambda u, v: sum(a * b for a, b in zip(u, v))

def strict_face(S, tri):
    N = nullspace([S[i] for i in tri])
    if len(N) != 2: return False
    img = []
    for j, s in enumerate(S):
        if j in tri: continue
        z = (dot(N[0], s), dot(N[1], s))
        if z == (0, 0): return False
        img.append(z)
    if not img: return True
    cr = lambda u, v: u[0] * v[1] - u[1] * v[0]
    for s0 in img:  # s0 = most clockwise vector of an open half-plane
        ok = True
        for s in img:
            c = cr(s0, s)
            if c < 0 or (c == 0 and s[0] * s0[0] + s[1] * s0[1] < 0): ok = False; break
        if ok: return True
    return False

def faces(A, B, X):
    S = A + B + X; nA, nB = len(A), len(B)
    out = set()
    for i in range(nA):
        for j in range(nB):
            for k in range(len(X)):
                if strict_face(S, (i, nA + j, nA + nB + k)): out.add((i, j, k))
    return out

R = lambda lo, hi: F(random.randint(lo, hi), random.randint(1, 3))

def shape(nA, nB, nX, broken=None):
    while True:
        c = R(-4, 6); l = [R(-3, 3) for _ in range(3)]
        A = []; B = []; X = []
        for _ in range(200):
            p = [R(-6, 6) for _ in range(3)]
            if (c + dot(l, p) > 0) or (broken == 'A' and len(A) == 0): A.append([F(1), F(0)] + p)
            if len(A) == nA: break
        for _ in range(200):
            q = [F(0), R(-6, 6), R(-6, 6)]
            if (dot(l, q) < 1) or (broken == 'B' and len(B) == 0 and dot(l, q) > 1): B.append([F(0), F(1)] + q)
            if len(B) == nB: break
        for _ in range(400):
            w = [R(-6, 6) for _ in range(3)]; t = c + dot(l, w)
            if t > 0 and all(x[1] != t for x in X): X.append([F(1), t] + w)
            if len(X) == nX: break
        if len(A) == nA and len(B) == nB and len(X) == nX:
            if broken == 'A' and all(c + dot(l, a[2:]) > 0 for a in A): continue
            if broken == 'B' and all(dot(l, b[2:]) < 1 for b in B): continue
            return c, l, A, B, X

def transform(c, l, v, tau):  # (v1, h + tau v1, v')
    h = v[1] - c * v[0] - dot(l, v[2:])
    return [v[0], h + tau * v[0]] + v[2:]

def run(nshapes, broken=None, seed=1):
    random.seed(seed); stats = dict(shapes=0, faces=0, same=0, hyp_ok=0, neg_scale=0)
    for s in range(nshapes):
        nA, nB, nX = random.randint(2, 5), random.randint(2, 5), random.randint(2, 5)
        c, l, A, B, X = shape(nA, nB, nX, broken)
        tau = R(-5, 5)
        A2 = [transform(c, l, a, tau) for a in A]
        X2 = [transform(c, l, x, tau) for x in X]
        B2 = []; neg = False
        for b in B:
            bt = transform(c, l, b, tau); f = bt[1]   # f = 1 - l.q
            if f <= 0: neg = True
            B2.append([y / f for y in bt])           # forced rescale to second coordinate 1
        # hypotheses of the bent-wall theorem on the new vectors
        hyp = (all(x[1] == tau for x in X2) and all(a[0] == 1 and a[1] < tau for a in A2)
               and all(b[0] == 0 and b[1] == 1 and b[2] == 0 for b in B2)
               and all(x[0] == 1 for x in X2))
        f1 = faces(A, B, X); f2 = faces(A2, B2, X2)
        stats['shapes'] += 1; stats['faces'] += len(f1); stats['same'] += (f1 == f2)
        stats['hyp_ok'] += hyp; stats['neg_scale'] += neg
    return stats

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    print('main   ', run(n, None, 1))
    print('ctrl B ', run(n // 2, 'B', 2))   # some b with l.q > 1
    print('ctrl A ', run(n // 2, 'A', 3))   # some a with c + l.p <= 0
    # Q5 example: x1=(1,1,0,0,0), x2=(1,2,1,0,0), a=(1,0,-2,0,0), b=(0,1,0,0,0)
    # any g with g(x1)=g(x2)=0 has g(a)=g(b): check on the null space
    N = nullspace([[1, 1, 0, 0, 0], [1, 2, 1, 0, 0]])
    a = [1, 0, -2, 0, 0]; b = [0, 1, 0, 0, 0]
    print('Q5 g(a)-g(b) on basis of {g : g(X)=0}:', [dot(g, a) - dot(g, b) for g in N])
