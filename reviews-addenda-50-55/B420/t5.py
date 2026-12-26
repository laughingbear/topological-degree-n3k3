# Helper 6: heights h; pairs of T1,T2,T3 (three heights + four LP unknowns each). LP float -> rational check
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
from itertools import combinations
def vecs(q,P,R): 
    q=Fr(q); return dict(a=(0,0,1,1),a1=(0,0,1,q**-4),b=(1,-P,0,1/q),b2=(1,-P-3,0,q**5),c=(1,R,1,0),c1=(1,R+2,q**4,0),c2=(1,R+3,q**6,0))
T=[('a','b','c'),('a1','b','c1'),('a','b2','c2')]
def inv(A):
    n=len(A); M=[list(map(Fr,r))+[Fr(i==j) for j in range(n)] for i,r in enumerate(A)]
    for c in range(n):
        k=next(i for i in range(c,n) if M[i][c]!=0); M[c],M[k]=M[k],M[c]; M[c]=[x/M[c][c] for x in M[c]]
        for i in range(n):
            if i!=c: M[i]=[x-M[i][c]*y for x,y in zip(M[i],M[c])]
    return [r[n:] for r in M]
def feas(V,ts):
    nm=list(V); N=7+4*len(ts); G=[];E=[]
    for k,t in enumerate(ts):
        for i,n in enumerate(nm):
            row=np.zeros(N); sc=max(map(float,map(abs,V[n]))); row[7+4*k:11+4*k]=[float(x)/sc for x in V[n]]; row[i]=-1/sc
            (E if n in t else G).append(row)
    # scale-free: margin variable
    A=np.array([list(r)+[1] for r in G]); Ae=np.array([list(r)+[0] for r in E]); c=np.zeros(N+1); c[-1]=-1
    s=linprog(c,A,np.zeros(len(A)),Ae,np.zeros(len(Ae)),[(-1e3,1e3)]*N+[(None,1)],method='highs')
    return -s.fun, s.x
for q,P,R in ((8,2,2),(8,1,2),(16,3,4),(4,1,1)):
    V=vecs(q,P,R); print("q,P,R",q,P,R,"all three:",feas(V,T)[0],"pairs:",[round(feas(V,p)[0],6) for p in combinations(T,2)])
