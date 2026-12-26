# Reader A: exact value of sum_{s=6..V} C(V-L-4, s-5) / (s C(V,s)) vs 24/(L(L+1)(L+2)(L+3)(L+4))
from fractions import Fraction
from math import comb
for V in (12, 23, 50, 200, 1000):
    row = []
    for L in range(1, 7):
        S = sum(Fraction(comb(V-L-4, s-5), s*comb(V, s)) for s in range(6, V+1))
        lim = Fraction(24, L*(L+1)*(L+2)*(L+3)*(L+4))
        row.append(f'L={L}: 1/S={float(1/S):.4f} (limit {float(1/lim):.0f}) ratio S/lim={float(S/lim):.5f}')
    print(V, '; '.join(row))
