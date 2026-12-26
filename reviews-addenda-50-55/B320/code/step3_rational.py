"""Part C: exact rational tests d<=6. Random sparse strictly upper N, M random element of the centralizer of N within
strictly upper triangular matrices. Checks maxima bounds AND, for random chains (generic and special start vectors),
dim(C_a cap C_c)<=1, dim(C_a cap C_b)<=1, dim(C_b cap C_c)<=1, dim(C_b cap (C_a+C_c))<=2, dim(C_a+C_b+C_c)>=la+lb+lc-3."""
import random, sympy as sp
random.seed(320)

def rk(vs, d):
    if not vs: return 0
    return sp.Matrix.hstack(*vs).rank()

def chain(B, v):
    out = []
    while any(x != 0 for x in v):
        out.append(v); v = B * v
    return out

def rand_in(basis):
    if not basis: return None
    mode = random.random()
    if mode < 0.5:
        coeffs = [random.randint(-3, 3) for _ in basis]
    else:  # special: a single basis vector or two
        coeffs = [0]*len(basis)
        for _ in range(random.randint(1, 2)): coeffs[random.randrange(len(basis))] = random.choice([1, -1, 2])
    v = sp.zeros(basis[0].shape[0], 1)
    for c, b in zip(coeffs, basis): v += c * b
    return v

def gen(d):
    pos = [(i, j) for i in range(d) for j in range(i+1, d)]
    dens = random.choice([0.15, 0.3, 0.5, 0.8])
    N = sp.zeros(d, d)
    for (i, j) in pos:
        if random.random() < dens: N[i, j] = random.choice([1, -1, 2, 1])
    syms = sp.symbols(f'm0:{len(pos)}')
    M = sp.zeros(d, d)
    for s, (i, j) in zip(syms, pos): M[i, j] = s
    eqs = list(N*M - M*N)
    sol = sp.linsolve([e for e in eqs if e != 0], syms) if any(e != 0 for e in eqs) else None
    if sol is None:
        free = list(syms); expr = list(syms)
    else:
        expr = list(list(sol)[0]); free = sorted(set().union(*[e.free_symbols for e in expr]), key=str)
    sub = {}
    sparse = random.random() < 0.5
    for f in free:
        sub[f] = (random.choice([0, 0, 1, -1]) if sparse else random.randint(-2, 2))
    Mv = sp.zeros(d, d)
    for e, (i, j) in zip(expr, pos): Mv[i, j] = sp.sympify(e).subs(sub)
    # random mixing (N,M) -> (aN+bM, cN+eM) keeps commuting nilpotent pair
    if random.random() < 0.3:
        a, b, c, e = [random.randint(-2, 2) for _ in range(4)]
        N, Mv = a*N + b*Mv, c*N + e*Mv
    assert N*Mv == Mv*N
    return N, Mv

def maxlen(A, B, d):
    rA = A.rank(); P = sp.eye(d)
    for k in range(d+1):
        if sp.Matrix.vstack(A, P).rank() == rA: return k
        P = P*B

worst = dict(pair=-9, triple=-9, ac=0, ab=0, bc=0, b_ac=0, spanfail=0)
trials = 0
for d in range(1, 7):
    for t in range(150 if d < 6 else 250):
        N, M = gen(d); trials += 1
        la, lb, lc = maxlen(N, M, d), maxlen(N-M, N, d), maxlen(M, N, d)
        worst['pair'] = max(worst['pair'], max(la+lb, la+lc, lb+lc) - d)
        worst['triple'] = max(worst['triple'], la+lb+lc - d)
        KN, KM, KD = N.nullspace(), M.nullspace(), (N-M).nullspace()
        for _ in range(4):
            Ca = chain(M, rand_in(KN)); Cc = chain(N, rand_in(KM)); Cb = chain(N, rand_in(KD))
            ra, rb, rc = len(Ca), len(Cb), len(Cc)
            def inter(X, Y): return rk(X, d) + rk(Y, d) - rk(X + Y, d)
            worst['ac'] = max(worst['ac'], inter(Ca, Cc)); worst['ab'] = max(worst['ab'], inter(Ca, Cb)); worst['bc'] = max(worst['bc'], inter(Cb, Cc))
            worst['b_ac'] = max(worst['b_ac'], inter(Cb, Ca + Cc))
            if rk(Ca+Cb+Cc, d) < ra+rb+rc-3: worst['spanfail'] += 1
    print(d, dict(worst), flush=True)
print('trials', trials, 'final', worst)
