# Corollary 11 steps 1-5, exact, on real M3 families (faces in R^5), incl. complete grids found by LP
import random,time,sys,itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
import sympy
def solve_grid(M,V,rng):
    # unknown p_i,q_j,x_k in R^3 (values on plane z=(v1,v2,1)), eps
    nv=3*(M+M+2*M-1)+1; A=[];Ae=[]
    ip=lambda i:3*i; iq=lambda j:3*(M+j); ix=lambda k:3*(2*M+k)
    for i in range(M):
        for j in range(M):
            z=np.array([V[i][j][0],V[i][j][1],1.])
            r=np.zeros(nv);r[ip(i):ip(i)+3]+=z;r[iq(j):iq(j)+3]+=z;r[ix(i+j):ix(i+j)+3]-=z;Ae.append(r)
            for a in range(M):
                if a!=i: r=np.zeros(nv);r[ip(i):ip(i)+3]+=z;r[ip(a):ip(a)+3]-=z;r[-1]=1;A.append(r)
                if a!=j: r=np.zeros(nv);r[iq(j):iq(j)+3]+=z;r[iq(a):iq(a)+3]-=z;r[-1]=1;A.append(r)
            for k in range(2*M-1):   # w_ij(z)=min of w
                if k!=i+j: r=np.zeros(nv);r[ix(i+j):ix(i+j)+3]+=z;r[ix(k):ix(k)+3]-=z;r[-1]=1;A.append(r)
    c=np.zeros(nv);c[-1]=-1
    s=linprog(c,A_ub=np.array(A),b_ub=np.zeros(len(A)),A_eq=np.array(Ae),b_eq=np.zeros(len(Ae)),bounds=[(-100,100)]*(nv-1)+[(0,1)],method='highs')
    if s.status!=0: return 0,None
    return s.x[-1],s.x
def exact(M,V,sol,D=10**7):
    g=lambda o:tuple(F(int(round(t*D)),D) for t in sol[o:o+3])
    P=[g(3*i) for i in range(M)];Q=[g(3*(M+j)) for j in range(M)];X=[g(3*(2*M+k)) for k in range(2*M-1)]
    dot=lambda a,z:sum(s*t for s,t in zip(a,z))
    mem=[]
    for i in range(M):
        for j in range(M):
            z=[F(int(round(V[i][j][0]*D)),D),F(int(round(V[i][j][1]*D)),D),F(1)]
            n=[P[i][t]+Q[j][t]-X[i+j][t] for t in range(3)]
            val=dot(n,z);nn=n[0]**2+n[1]**2
            if nn==0: return None
            z[0]-=val*n[0]/nn;z[1]-=val*n[1]/nn
            l=[-dot(P[i],z),-dot(Q[j],z)]+z
            mem.append((i,j,l))
    vec=[('p',i,(F(1),F(0))+P[i]) for i in range(M)]+[('q',j,(F(0),F(1))+Q[j]) for j in range(M)]+[('x',k,(F(1),F(1))+X[k]) for k in range(2*M-1)]
    for i,j,l in mem:
        for n,t,v in vec:
            e=dot(l,v); on=(n,t) in (('p',i),('q',j),('x',i+j))
            if (e!=0) if on else (e<=0): return None
    return vec,mem
def rank(rows):
    return sympy.Matrix([[sympy.Rational(x.numerator,x.denominator) for x in r] for r in rows]).rank()
def chain(vec,mem,bug=False):
    dot=lambda a,z:sum(s*t for s,t in zip(a,z))
    u=[sum(v[2][t] for v in vec) for t in range(5)]
    if bug: u=[vec[0][2][t]-vec[1][2][t] for t in range(5)]
    L=[]
    for i,j,l in mem:
        s=dot(l,u)
        if s<=0: return 'lu<=0'
        L.append((i,j,[t/s for t in l]))
    # complement: drop coordinate e with u[e]!=0
    e=next(t for t in range(5) if u[t]!=0)
    pr={}
    for n,t,v in vec:
        h=v[e]/u[e]; pr[n,t]=([v[r]-h*u[r] for r in range(5)],h)
    for i,j,l in L:
        for (n,t),(v,h) in pr.items():
            on=(n,t) in (('p',i),('q',j),('x',i+j)); m=-dot(l,v)
            if (h!=m) if on else (h<=m): return 'height'
        if rank([pr['p',i][0],pr['q',j][0],pr['x',i+j][0]])<3: return 'dep'
    ks=list(pr)
    for a,b in itertools.combinations(ks,2):
        va,vb=pr[a][0],pr[b][0]
        if rank([va,vb])<2 and dot(va,vb)>0: return 'same ray'
    return 'ok'
if __name__=='__main__':
    rng=random.Random(2);from collections import Counter
    for M,T in ((2,20),(3,45)):
        t=time.time();C=Counter();B=Counter();best=0;tr=0
        cur=None
        while time.time()-t<T:
            tr+=1
            V=[[(i+rng.gauss(0,.35),j+rng.gauss(0,.35)) for j in range(M)] for i in range(M)]
            if rng.random()<.5: V=[[(rng.gauss(0,1),rng.gauss(0,1)) for j in range(M)] for i in range(M)]
            e,s=solve_grid(M,V,rng)
            if e>best:best=e
            if e<1e-4: continue
            r=exact(M,V,s)
            if r is None: C['rounding']+=1;continue
            C[chain(*r)]+=1;B[chain(*r,bug=True)]+=1
        print('M',M,'tries',tr,'best eps',best,'chain',dict(C),'control wrong u',dict(B),flush=True)
