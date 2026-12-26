import random,sys
from fractions import Fraction as F
from shapes import *
rng=random.Random(5);bad=0;cnt=0;kinds=set()
for it in range(60):
    V=rng.choice([6,7,7,8,8,9,10]);X=grow(V,rng)
    near=rng.random()<.5
    W=[tuple(x+rng.randint(-300,300) for x in v) if near else tuple(rng.randint(-99,99) for _ in range(4)) for v in X]
    if near:
        c=[sum(v[i] for v in X)//V for i in range(4)];W=[tuple(a-b for a,b in zip(w,c)) for w in W]
    try:s=Shape(X,W)
    except ValueError: continue
    A=s.degree();d=A[0];q=sum(s.facesign(T)<0 for T in s.surf);D=A[1]+F(q,2)
    DEF=[2,0,1,2,0];sd=0;z=0;jm=0;ev=F(0);j1=0;nh=0
    for T in C(range(V),4):
        for B in s.B[T]:
            for v in B:
                S=(v,)+T;l=[s.lam(S,i) for i in range(5)]
                if l.count(1)%2==0: ev+=pi(len(B))
                if len(B)==1:
                    nh+=1;a=l[1:].count(1);sd+=DEF[a];z+=4-a
                    j=sum(tuple(sorted((v,)+tuple(x for x in T if x!=y))) not in s.surfset for y in T);jm+=j-2;j1+=j==1
    E3=sum(len(ring(s,*sorted(e)))==3 for e in s.edges)
    ok=[2*V*V-12*d==F(17,2)*V-F(9,2)+F(5,2)*q+sd+F(3,2)*ev, 7*V+F(5,2)*q+3*D+sd==2*V*V-12*d, nh==V*(V-4), z==V*(V-5)+4*q, jm==-2*V, j1==2*E3, 2*D==V-3+ev]
    cnt+=1; kinds.add((V,d,q))
    if not all(ok): bad+=1;print(V,d,q,ok)
print('shapes',cnt,'bad',bad,sorted(kinds)[:60])
