import itertools
from circ import circle
from p822 import det4
d=[(1,0),(-1,1),(-1,-1)]  # half-planes H12,H23,H31 from the z-axis
def pt(k,r,z): return (r*d[k][0],r*d[k][1],z,1)
R={'p1':pt(0,10,11),'p2':pt(0,10,-13),'u3':pt(1,37,2),  # placeholder names
}
R={}
# T1 in wedge P1 (between H31 and H12): edge on H12, corner on H31 ; cyclic
R['a1'],R['a2']=pt(0,10,11),pt(0,11,-13); R['a3']=pt(2,37,2)
R['b1'],R['b2']=pt(1,12,17),pt(1,13,-19); R['b3']=pt(0,41,3)
R['c1'],R['c2']=pt(2,9,23),pt(2,14,-29); R['c3']=pt(1,43,-5)
T=[('a1','a2','a3'),('b1','b2','b3'),('c1','c2','c3')]
print('coplanar 4-sets',sum(det4([R[x] for x in f])==0 for f in itertools.combinations(R,4)))
print('circle 123',circle(T,R,True),'circle 132',circle([T[0],T[2],T[1]],R,True))
# pairs crossing? exact: C_i and C_j meet only in 0
from circ import lp_feasible
for s,t in itertools.combinations(T,2):
    cols=[R[p] for p in s]+[tuple(-x for x in R[p]) for p in t]
    rows=[[c[r] for c in cols]+[0] for r in range(4)]+[[1]*6+[1]]
    print(s[0][0],t[0][0],'cross',lp_feasible(rows,6)[0])
# convex function of the division: Y = max of linear functions, one for each wedge
def lin(P,x): return P[0]*x[0]+P[1]*x[1]
# wedges: P1 between H31,H12 ; P2 between H12,H23 ; P3 between H23,H31. Y values at directions d all 1
from fractions import Fraction as Fr
def solve(u,v):
    D=u[0]*v[1]-u[1]*v[0]; return (Fr(v[1]-u[1],D),Fr(u[0]-v[0],D))
W=[solve(d[2],d[0]),solve(d[0],d[1]),solve(d[1],d[2])]
for i,t in enumerate(T):
    for p in t:
        vals=[lin(w,R[p]) for w in W]; assert vals[i]==max(vals)
print('Y regular ok',W)
