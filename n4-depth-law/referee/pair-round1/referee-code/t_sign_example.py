# Explicit integer examples for the sign correction in Proposition A (exact arithmetic).
import numpy as np, itertools
from core import *
rng=np.random.default_rng(1)
def ew(C,T):
    vals=set()
    for _ in range(7):
        while True:
            try: vals.add(exact_w(C,T,[int(v) for v in rng.integers(-10**4,10**4,4)])); break
            except ValueError: pass
    assert len(vals)==1; return vals.pop()
P=[[0,0,0],[0,1,0],[-1,-1,-1],[-1,-1,1],[2,3,5],[1,0,0]]
C=[p+[-1] for p in P]
print("Example 1 (V=6), points P_0..P_5 =",P)
print("  facet determinants (authors' order):",[det_exact([list(r) for r in zip(*[C[g] for g in G])]) for G in sorted(authors_order(6).values())])
print("  omega_0(Z) =",omega(P,0)," exact link degree w_0 for C_k=(P_k,-1):",ew(C,[0]),"  for C_k=(P_k,+1):",ew([p+[1] for p in P],[0]))
print("  all vertices: omega =",[omega(P,v)[0] for v in range(6)]," w (lift -1) =",[ew(C,[v]) for v in range(6)])
# half-space example with non-zero values, small integers
best=None
for it in range(20000):
    V=8; P=[[int(v) for v in r] for r in rng.integers(-6,7,(V,3))]; x,y=4,0; X,Y=P[x],P[y]
    Zx=[p[:] for p in P]; Zx[x]=[2*Y[i]-X[i] for i in range(3)]
    o1,o2=omega(P,y)[0],omega(Zx,y)[0]
    if o1!=0 and o2!=0:
        C=[p+[-1] for p in P]; C[x]=[-c for c in X]+[1]; C[y]=[-c for c in Y]+[1]
        try:
            if any(det_exact([list(r) for r in zip(*[C[g] for g in G])])==0 for G in authors_order(V).values()): continue
            Cx=[r[:] for r in C]; Cx[x]=[-c for c in Cx[x]]
            print("Example 2 (V=8, half-space pair x=4, y=0), points =",P)
            print("  C_k=(P_k,-1), C_x=(-X,1), C_y=(-Y,1) as in RECORD 4.1:")
            print("  omega_y(Z) =",o1,", w_y(C^(x)) =",ew(Cx,[y]),";  omega_y(Z^{X*}) =",o2,", w_y(C) =",ew(C,[y]),"; w_xy =",ew(C,[x,y]),"; deg =",ew(C,[]),"; omega_x(Z) =",omega(P,x)[0])
            break
        except AssertionError: continue
