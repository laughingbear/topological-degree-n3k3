# exact independent check: strict separating functional with whole numbers for each pair of members
import sys,itertools,numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
def run(p,m,fn):
    P=[tuple(round(float(x)*10**4) for x in l.split()) for l in open(fn)]
    if not P: return print(p,m,"no file")
    A=lambda i:i+m-1; B=lambda j:p+m-1+j-1; C=lambda k:2*p+m-1+k-1
    flat=all(P[i][3]==0 for i in range(2*p+m-1))
    T=[(A(j-k),B(j),C(k)) for j in range(1,p+1) for k in range(1,m+1)]
    for t in T: assert np.linalg.matrix_rank(np.array([P[i] for i in t],float))==3
    dot=lambda u,v:sum(x*y for x,y in zip(u,v)); bad=0
    for s,t in itertools.combinations(T,2):
        sh=set(s)&set(t); assert len(sh)<=1
        if sh:
            v=P[sh.pop()]; r=max(range(4),key=lambda i:abs(v[i])); basis=[]
            for i in range(4):
                if i!=r: e=[0]*4; e[i]=v[r]; e[r]=-v[i]; basis.append(e)
        else: basis=[[int(i==j) for j in range(4)] for i in range(4)]
        com=set(s)&set(t)
        rows=[[dot(b,P[i])*sg for b in basis] for S,sg in((s,1),(t,-1)) for i in S if i not in com]
        M=np.array(rows,float); M/=np.linalg.norm(M,axis=1)[:,None]
        d=len(basis); r_=linprog([0]*d+[-1],A_ub=np.hstack([-M,np.ones((len(M),1))]),b_ub=[0]*len(M),bounds=[(-1,1)]*d+[(None,1)])
        w=[round(x*10**7) for x in r_.x[:d]]
        if not all(dot(w,q)>0 for q in rows): bad+=1
    print(p,m,"a,b in one plane:",flat,"members",len(T),"pairs without exact separation:",bad); 
    if (p,m)==(4,4): print(P)
for p,m,f in [(4,4,1),(3,3,1)]: run(p,m,f"out_{p}_{m}_{f}.txt")
