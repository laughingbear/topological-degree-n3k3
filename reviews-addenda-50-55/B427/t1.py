import random,numpy as np
from itertools import combinations as C, permutations
from fractions import Fraction as Q
from scipy.optimize import linprog
random.seed(3)
def det(a,b,c,d):
    u,v,w=[[y[i]-a[i] for i in range(3)] for y in (b,c,d)]
    return u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
def pierce(P,e,t): # open segment e meets closed triangle t (general position)
    if set(e)&set(t): return False
    p,q=P[e[0]],P[e[1]];a,b,c=[P[i] for i in t]
    if (det(a,b,c,p)>0)==(det(a,b,c,q)>0): return False
    s=[det(p,q,a,b)>0,det(p,q,b,c)>0,det(p,q,c,a)>0];return len(set(s))==1
def cross(P,s,t): return any(pierce(P,e,t) for e in C(s,2)) or any(pierce(P,e,s) for e in C(t,2))
def rels(P,T):
    n=len(P);R=[]
    for t in T:
        a,b,c=[P[i] for i in t];l={k:det(a,b,c,P[k]) for k in range(n) if k not in t}
        for p in l:
            for q in l:
                if l[p]>0>l[q]:
                    lam=Q(-l[q],l[p]-l[q]);z=[lam*P[p][i]+(1-lam)*P[q][i] for i in range(3)]
                    # affine coords in plane of t, drop a coordinate
                    for i,j in ((0,1),(0,2),(1,2)):
                        D=(b[i]-a[i])*(c[j]-a[j])-(b[j]-a[j])*(c[i]-a[i])
                        if D: break
                    be=Q((z[i]-a[i])*(c[j]-a[j])-(z[j]-a[j])*(c[i]-a[i]))/D;ga=Q((b[i]-a[i])*(z[j]-a[j])-(b[j]-a[j])*(z[i]-a[i]))/D
                    assert all(a[k]*(1-be-ga)+b[k]*be+c[k]*ga==z[k] for k in range(3))
                    r=[Q(0)]*n;r[p]+=lam;r[q]+=1-lam;r[t[0]]-=1-be-ga;r[t[1]]-=be;r[t[2]]-=ga;R.append(r)
    return R
def direct(P,T): # original definition as LP: y affine per triangle; margin 1
    n=len(P);A=[];b=[];Ae=[];m=n+4*len(T)
    for i,t in enumerate(T):
        for k in range(n):
            r=[0]*m;r[k]=-1
            for d in range(3): r[n+4*i+d]=P[k][d]/50
            r[n+4*i+3]=1
            if k in t: Ae.append(r)
            else: A.append(r);b.append(-1)
    s=linprog([0]*m,A_ub=A or None,b_ub=b or None,A_eq=Ae,b_eq=[0]*len(Ae),bounds=(None,None),method='highs');return s.status==0
def gordan(R):
    if not R: return True
    A=np.array([[float(x) for x in r] for r in R]);s=linprog([0]*A.shape[1],A_ub=-A,b_ub=[-1]*len(A),bounds=(None,None),method='highs');return s.status==0
def pts(n):
    while 1:
        P=[tuple(random.randint(-50,50) for _ in range(3)) for _ in range(n)]
        if all(det(*[P[i] for i in q]) for q in C(range(n),4)): return P
st={}
for it in range(3000):
    com=it%2;P=pts(6-com+it%3);T=[(0,1,2),(0,3,4) if com else (3,4,5)]
    x=cross(P,*T);d=direct(P,T);g=gordan(rels(P,T));st[com,x,d,g]=st.get((com,x,d,g),0)+1
print("(common corner, cross, heights by definition, by Lemma 0):",st)
f=0;N=0
for it in range(20000):
    P=pts(9);T=[(0,1,2),(3,4,5),(6,7,8)]
    if any(cross(P,a,b) for a,b in C(T,2)): continue
    N+=1;g=gordan(rels(P,T))
    if not g:
        f+=1
        if f==1:
            R=rels(P,T);A=np.array([[float(x) for x in r] for r in R]);s=linprog([0]*len(R),A_eq=np.vstack([A.T,np.ones(len(R))]),b_eq=[0]*9+[1],method='highs-ds')
            S=[i for i in range(len(R)) if s.x[i]>1e-10]
            import sympy as sp
            M=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in R[i]] for i in S]).T;ns=M.nullspace()
            print("3 disjoint triangles no heights",P,"exact cert dims",len(ns),[str(v) for v in (ns[0]/ns[0][0])] if ns else None, "direct LP feasible:",direct(P,T))
print("noncrossing triples",N,"without heights",f)
