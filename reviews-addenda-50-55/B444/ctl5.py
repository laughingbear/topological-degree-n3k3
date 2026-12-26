# control: real triples with common heights satisfy my rank-5 clauses (exact integer dets); rules never match them
import random, itertools as it, numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from r2 import *
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for i in range(n-1):
        if M[i][i]==0:
            for r in range(i+1,n):
                if M[r][i]!=0: M[i],M[r]=M[r],M[i]; s=-s; break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//prev
        prev=M[i][i]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
random.seed(5); R=table()
def match(rule,N,P):
    ix={a:i for i,a in enumerate(N)}
    D=lambda f:sg(det([P[ix[a]] for a in f]))
    v=[D(f) for f in rule[1]]+[-D(f) for f in rule[2]]
    return abs(sum(v))==len(v)
for nm,T,N in (("P",TP,RP),("Q",TQ,RQ)):
    n=len(N); ix={a:i for i,a in enumerate(N)}; _,cl,_,_=rank5(N,T,[],[]); subs=list(it.combinations(range(n+1),5))
    good=bad=tot=viol=m1=0; hits={}
    while good<120:
        tot+=1; P=[[random.randint(-99,99) for _ in range(4)] for _ in N]
        A=[];b=[];E=[]                    # unknown h (n), y (3x4), margin
        for t,tr in enumerate(T):
            for i in range(n):
                r=[0]*(n+13); r[i]=-1
                for d in range(4): r[n+4*t+d]=P[i][d]/100
                if N[i] in tr: E.append(r)
                else: r[-1]=1; A.append(r)
        o=linprog([0]*(n+12)+[-1],A_ub=A,b_ub=[0]*len(A),A_eq=E,b_eq=[0]*len(E),bounds=[(-1,1)]*n+[(None,None)]*12+[(None,1)])
        ok=o.x[-1]>1e-3
        mt=[r[0] for r in R if r[0][0]==nm and match(r,N,P)]
        if not ok:
            bad+=1
            for r in mt: hits[r]=hits.get(r,0)+1
            continue
        good+=1; m1+=len(mt)
        Q=[P[i]+[round(o.x[i]*10**8)] for i in range(n)]+[[0,0,0,0,1]]
        s=[0]+[sg(det([Q[i] for i in u])) for u in subs]; assert 0 not in s[1:]
        viol+=sum(not any(s[abs(x)]*x>0 for x in c) for c in cl)
    print("shape",nm,"random triples",tot,"with common heights",good,"violated clauses",viol,"rule matches among these",m1,"; matches among the others",hits)
