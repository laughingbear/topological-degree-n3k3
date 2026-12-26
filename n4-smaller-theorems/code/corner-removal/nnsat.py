# two edges u v of degree 5 with both ends normal, on the same pair pq, at distance g along the fan at pq (g = 1, 2, 3 share corners, g >= 4 disjoint)
# named corners: x, p, q and consecutive fan corners c0 c1 c2 c3 (edge c1c2) and d0 d1 d2 d3 (edge d1d2)
import sys
from om import model, same
from pysat.solvers import Solver
from itertools import product, combinations
def run(g,rings):
    k=4+min(g,4); n=3+k; x,p,q=0,1,2; c=[3+i for i in range(k)]; C,lit=model(n); st=[0, g if g<4 else 4]; ts=set()
    for s in st:
        for i in range(3): ts.add((p,q,c[s+i],c[s+i+1]))
    for t in ts: same(C,lit,t,[y for y in range(n) if y not in t],(x,))
    F=set()
    for s,r in zip(st,rings):
        a,u,v,b=c[s:s+4]
        for (y,z,w) in ((u,a,v),(v,u,b)):                       # normal: ring of the edge x-y is p z q w
            for h in (p,q):
                for e in (z,w): F.add(tuple(sorted((x,y,h,e))))
        P,Q=(p,q) if r==0 else (q,p)                             # ring of uv: x Q w1 w2 P
        w1,w2=(a,b)
        for e in ((x,P),(x,Q),(Q,w1),(w1,w2),(w2,P)): F.add(tuple(sorted((u,v)+e)))
    for t in F: same(C,lit,t,[y for y in range(n) if y not in t])
    C.append([lit((0,1,2,3,4))]); s=Solver(name='cadical153',bootstrap_with=C); a=s.solve(); s.delete(); return n,a
if __name__=='__main__':
    print('one edge',run(0,(0,))) if 0 else None
    for g in (1,2,3,4):
        for r in product((0,1),repeat=2): print('distance',g,'orientation',r,run(g,r),flush=True)
