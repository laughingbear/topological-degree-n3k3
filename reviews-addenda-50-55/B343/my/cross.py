# Lemmas 1 and 3 on random integer triangles: exact crossing test against strict LP feasibility of common heights
import random,itertools as it
from fractions import Fraction as F
from scipy.optimize import linprog
from collections import Counter
rng=random.Random(3)
def d3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def sub(a,b):return[x-y for x,y in zip(a,b)]
def vol(P,a,b,c,d):return d3(sub(P[b],P[a]),sub(P[c],P[a]),sub(P[d],P[a]))
def pierce(P,p,q,t):  # segment pq through triangle t
    a,b,c=t
    if vol(P,a,b,c,p)*vol(P,a,b,c,q)>0:return False
    s=[vol(P,p,q,a,b)>0,vol(P,p,q,b,c)>0,vol(P,p,q,c,a)>0];return len(set(s))==1
def crossing(P,t,u):
    return any(not set(e)&set(w) and pierce(P,*e,w) for x,w in((t,u),(u,t)) for e in it.combinations(x,2))
def heights(P,T):
    n=len(P);A=[];b=[]
    for i,t in enumerate(T):  # unknown h (n), y_i (4 each); y=h on t, y<=h-1 else
        for k in range(n):
            r=[0]*(n+4*len(T));r[n+4*i:n+4*i+4]=[*P[k],1];r[k]=-1
            if k in t:A.append(r);b.append(0);A.append([-x for x in r]);b.append(0)
            else:A.append(r);b.append(-1)
    return linprog([0]*(n+4*len(T)),A_ub=A,b_ub=b,bounds=(None,None),method='highs').status
C=Counter()
for _ in range(3000):
    sh=rng.choice([0,1,2]);n=6-sh+rng.choice([0,0,2])
    P=[[rng.randint(-20,20) for _ in range(3)] for _ in range(n)]
    if any(vol(P,*q)==0 for q in it.combinations(range(n),4)):continue
    t=(0,1,2);u=tuple(range(3-sh,6-sh)) 
    C[sh,'cross' if crossing(P,t,u) else 'no cross',{0:'heights',2:'none'}.get(heights(P,[t,u]),'?')]+=1
for k,v in sorted(C.items()):print('shared corners',*k,v)
