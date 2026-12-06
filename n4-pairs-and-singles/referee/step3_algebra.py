"""Item 6: Step 3 identity, symbolically."""
import sympy as sp
V, k, m, b = sp.symbols('V k m b')
h = 2*k + m
f = h*b - h*(h-1)/sp.Integer(2)
own_slots_pair = 2*(V-4) - 10*(k-1) - 8*m            # both fans
free_slots_single = V - 4 - 5*k - 4*(m-1)
own_bound = own_slots_pair/sp.Integer(2) - 1          # partner trick + two end triples
single_bound = free_slots_single/sp.Integer(2) + sp.Rational(1,2)
S = k*own_bound + 6*k*(k-1)/sp.Integer(2) + m*single_bound + sp.Rational(9,2)*k*m + 3*m*(m-1)/sp.Integer(2)
S = sp.expand(S.subs(V, 2*b+3))
print('bound     =', S)
print('f_b(h) - k =', sp.expand(f - k))
print('difference =', sp.simplify(S - (f - k)))
# also the claim's intermediate form
print('claim form :', sp.expand(h*b - 2*k**2 - 2*k*m - m**2/sp.Integer(2) + m/sp.Integer(2)) - S == 0)
# the 'per pair' own expression as printed in the claims
print('own(P) printed = (V-4)-5(k-1)-4m-1 equals (#own)/2-1:', sp.simplify((V-4)-5*(k-1)-4*m-1 - own_bound) == 0)
# count check: total slots = h (V-4)
tot = k*(own_slots_pair + 2*5*(k-1) + 2*4*m) + m*(free_slots_single + 5*k + 4*(m-1))
print('all slots accounted: ', sp.simplify(tot - h*(V-4)) == 0)
