# S22: own exact recomputation of S16's 3 x m family (Fractions only)
from fractions import Fraction as Fr
import itertools, sys
sys.path.insert(0, '.')
import gridcheck as g
L = [2, 5, 10, 1, 8]; gv = [-3, -4, 2, -4, -1]; hv = [-20, -75, 200, -4, -320]
Y = {1: [0, 36, 35, -20, 6], 2: [12, 0, 1, -7, -6], 3: [116, 5, 0, -42, -200]}
def sc(c):  # sign changes of coefficient list ordered by base
    s = [x for _, x in sorted(c) if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0)), ''.join('+' if x > 0 else '-' for x in s)
for j in (1, 2, 3):
    fc = [(L[l], Fr(Y[j][l]*gv[l])) for l in range(5)]
    qc = [(Fr(1, L[l]), Fr(Y[j][l]*hv[l], L[l]**j)) for l in range(5)]   # q_j(t) = sum coef * (1/L)^t
    f = lambda t, c=fc: sum(a*Fr(b)**t for b, a in c)
    q = lambda t, c=qc: sum(a*Fr(b)**t for b, a in c)
    fd = sum(a*Fr(1) for b, a in fc)  # f(0)
    # derivative at 0: sum a ln b ; sign check via float only for info
    import math
    print(f"j={j}: f(0)={f(0)} f(1)={f(1)} f(-1)={f(-1)} signs(f)={sc(fc)} f'(0)~{sum(float(a)*math.log(b) for b,a in fc):.4f}")
    print(f"      q(0)={q(0)} q(1)={q(1)} q(-1)={q(-1)} signs(q)={sc(qc)} q'(0)~{sum(float(a)*math.log(b) for b,a in qc):.4f}")
    print(f"      f coeffs by base: {sorted(fc)}; q coeffs by base: {sorted(qc)}")
# ranks of e_j, g, G^-j h
for j in (1, 2, 3):
    e = [1 if l == j-1 else 0 for l in range(5)]
    print("rank e_j, g, G^-j h for j =", j, ":", g.rank([e, gv, [Fr(hv[l], L[l]**j) for l in range(5)]]))
def vec(kind, i):
    if kind == 'b': return [Fr(1 if l == i-1 else 0) for l in range(5)]
    if kind == 'c': return [Fr(gv[l])*Fr(L[l])**i for l in range(5)]
    if kind == 'a': return [Fr(hv[l])*Fr(L[l])**(-i) for l in range(5)]
def integral(v):
    import math
    d = 1
    for x in v: d = d*x.denominator//math.gcd(d, x.denominator)
    w = [int(x*d) for x in v]; gg = 0
    for x in w: gg = math.gcd(gg, x)
    return [x//gg for x in w]
def instance(m, fn):
    labs = [('b', j) for j in (1, 2, 3)] + [('c', k) for k in range(1, m+1)] + [('a', i) for i in range(1-m, 3)]
    with open(fn, 'w') as F:
        F.write("# 3 x m instance of S16's family, built by S22, file labels: a<x> = a_(-x), c<-k> = c_k\nPOINTS\n")
        for t, i in labs:
            name = {'a': f"a{-i}", 'b': f"b{i}", 'c': f"c{-i}"}[t]
            F.write(name + ' ' + ' '.join(map(str, integral(vec(t, i)))) + '\n')
        F.write("FUNCTIONALS\n"); hs = [0]*5
        for j in (1, 2, 3):
            for k in range(1, m+1):
                y = integral([Fr(Y[j][l])*Fr(L[l])**(-k) for l in range(5)])
                hs = [a+b for a, b in zip(hs, y)]
                F.write(f"a{k-j} b{j} c{-k} " + ' '.join(map(str, y)) + '\n')
        F.write("HALFSPACE\n" + ' '.join(map(str, hs)) + "\n")
if __name__ == '__main__':
    for m in map(int, sys.argv[1:]):
        instance(m, f"fam3_m{m}.txt")
