import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # bundle folder (works with python3 -I)
import sys, itertools
from enc4 import *
V = int(sys.argv[1]); b=(V-3)//2; U = tuple(sorted({(-2)%V,0,1,3})); d=int(sys.argv[2]) if len(sys.argv)>2 else 5
e = E4(V, U, d)
W1 = (0,1,2,3,4); W2 = tuple(sorted({(-3)%V,(-2)%V,(-1)%V,0,1}))
def circ(Q): return [(-1) ** i * e.var[tuple(q for q in Q if q != Q[i])] for i in range(5)]
c1, c2 = circ(W1), circ(W2)
s = Cadical153(bootstrap_with=e.cl)
proj = c1 + c2; seen = []
while s.solve(assumptions=[e.GU[d]]):
    m = set(s.get_model()); v = tuple(1 if l in m else -1 for l in proj); seen.append(v)
    s.add_clause([-l if l in m else l for l in proj])
s.delete()
def cl(x): return 'CONST' + ('+' if x[0] > 0 else '-') if len(set(x)) == 1 else 'radon'
from collections import Counter
print(f'V={V} sum>={4*b-d}: {len(seen)} projected sign vectors on the two windows (circuit literals of W1={W1}, W2={W2})')
print('  (W1 type, W2 type):', Counter((cl(v[:5]), cl(v[5:])) for v in seen))
for v in seen: print('   ', v)
