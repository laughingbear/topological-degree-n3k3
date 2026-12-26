"""Remark 2: explicit Z^2-action on R^6 with three orbits satisfying (i) and (ii) of Lemma Z (d=1, Lam=Z^2).
Joint characters (sigma,tau) of S=rho(1,1), T=rho(1,0), coordinates in order x1,x2,x3,ya,yb,yc:
 x1=(1,1/2) on L_a,L_b; x2=(2,1) on L_b,L_c; x3=(1,1) on L_a,L_c; ya=(1,3) on L_a; yb=(4,2) on L_b; yc=(1/3,1) on L_c.
 (s=1, t=1, u=2.)  rho(p,q) = T^(p-q) S^q.  p_a_i = T^i a0, p_b_j = S^j b0, p_c_k = S^k c0."""
from fractions import Fraction as F
import itertools
sig = [F(1), F(2), F(1), F(1), F(4), F(1, 3)]
tau = [F(1, 2), F(1), F(1), F(3), F(2), F(1)]
def dpow(diag, n): return [x**n for x in diag]
def app(diag, v): return [a*b for a, b in zip(diag, v)]
def rho(p, q): return [t**(p-q) * s**q for s, t in zip(sig, tau)]
a0 = [1, 0, 1, 1, 0, 0]; b0 = [1, 1, 0, 0, 1, 0]; c0 = [0, 1, 1, 0, 0, 1]
pa = lambda i: app(dpow(tau, i), a0)
pb = lambda j: app(dpow(sig, j), b0)
pc = lambda k: app(dpow(sig, k), c0)
def ratio(u, v):  # u = mu v with mu>0 ? return mu or None
    mu = None
    for x, y in zip(u, v):
        if y == 0:
            if x != 0: return None
        else:
            r = F(x) / y
            if mu is None: mu = r
            elif r != mu: return None
    return mu if mu is not None and mu > 0 else None
R = range(-5, 6)
ok_i = True
for p, q in itertools.product(range(-3, 4), repeat=2):
    g = rho(p, q)
    for n in R:
        if ratio(app(g, pa(n)), pa(n+p-q)) is None: ok_i = False
        if ratio(app(g, pb(n)), pb(n+p)) is None: ok_i = False
        if ratio(app(g, pc(n)), pc(n+q)) is None: ok_i = False
# also homomorphism: rho(g)rho(h)=rho(g+h) trivially (diagonal); check one
assert app(rho(1, 2), rho(-3, 1)) == rho(-2, 3)
def rank(vs):
    A = [list(map(F, v)) for v in vs]; r = 0
    for c in range(len(A[0])):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]; A[i] = [x - f*y for x, y in zip(A[i], A[r])]
        r += 1
    return r
W = range(-8, 9); bad = 0; tested = 0
for fam in (pa, pb, pc):
    for i, j, k in itertools.combinations(W, 3):
        tested += 1
        if rank([fam(i), fam(j), fam(k)]) < 3: bad += 1
print('condition (i) on |p|,|q|<=3, |n|<=5:', ok_i)
print('condition (ii): triples tested', tested, 'in a 2-dim subspace:', bad)
print('ranks of families on window:', [rank([f(n) for n in W]) for f in (pa, pb, pc)], 'total rank', rank([f(n) for f in (pa, pb, pc) for n in W]))
