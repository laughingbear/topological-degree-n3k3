# (1) stop level for Theorem 12(b), X flat; (2) Prop 13 identity; (3) member count: hub groups by brute force
import random, sympy as sp
from fractions import Fraction as F
random.seed(3)
def rest(A,B,t,d,J):
    """a_p + t b_q vs d: rank halving; returns set of pairs not separated after J steps, and checks boxes are pure"""
    L=sorted([(a,0,i) for i,a in enumerate(A)]+[(d-t*b,1,j) for j,b in enumerate(B)])
    parts=[L]; good=0
    for s in range(J):
        new=[]
        for S in parts:
            h=len(S)//2; lo,hi=S[:h],S[h:]
            for U,V in((lo,hi),(hi,lo)):
                sg=1 if V is lo else -1
                pu=[z for z in U if z[1]==0]; qv=[z for z in V if z[1]==1]
                if pu and qv:
                    good+=len(pu)*len(qv)
                    for u in (pu[0],pu[-1]):
                        for v in (qv[0],qv[-1]): assert (u[0]-v[0])*sg>0
            new+=[lo,hi]
        parts=new
    R=set()
    for S in parts:
        p=[z[2] for z in S if z[1]==0]; q=[z[2] for z in S if z[1]==1]
        R|={(i,j) for i in p for j in q}
    assert good+len(R)==len(A)*len(B)
    return R
n=1024
A=random.sample(range(1,10**7),n); B=random.sample(range(1,10**7),n)
import math
for K in (1,4,16):
    for name,J in(("n^1/2",round(math.log2(n)/2)),("(Kn)^1/2",round(math.log2(n*K)/2))):
        U=set(); 
        for i in range(K):
            t=F(2*i+1,K)+F(1,9973); U|=rest(A,B,t,sorted(A)[n//2]+t*sorted(B)[n//2]+F(1,3),J)
        print("K",K,"stop",name,"2^J",2**J,"union of rest pairs / n^1.5 =",round(len(U)/n**1.5,2),"sqrtK",K**.5, "hub cost 2^J n / n^1.5", 2**J*n/n**1.5)
a,b,c1,c2,y1,y2=sp.symbols('A B c1 c2 y1 y2')
print(sp.simplify(((c1-b*c2)*(y1+a*y2)+(c2-a*c1)*(b*y1+y2))/(1-a*b)-(c1*y1+c2*y2)))
