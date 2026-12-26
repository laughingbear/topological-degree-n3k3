# fast version: least squares on the violated conditions (Gauss-Newton with damping), compiled. FLOAT
import numpy as np
from numba import njit
from slp import build
@njit(cache=True)
def resid(n1,n2,nx,pat,z,delta):
    G,R,C,D,own,E,ER,EC,ED=build(n1,n2,nx,pat,z)
    M=len(pat);w=E**2
    for r in range(len(G)):
        d=delta-G[r]
        if d>0: w[own[r]]+=d*d
    return w,G,R,C,D,own,E,ER,EC,ED
@njit(cache=True)
def cost(w,eps): return (w/(w+eps)).sum() if eps>0 else w.sum()
@njit(cache=True)
def lm(n1,n2,nx,pat,z,delta,eps,iters):
    M=len(pat);nv=len(z);ot=3*(n1+n2);lam=1e-2
    w,G,R,C,D,own,E,ER,EC,ED=resid(n1,n2,nx,pat,z,delta);c=cost(w,eps)
    H=np.zeros((nv,nv));g=np.zeros(nv)
    for it in range(iters):
        if w.max()<1e-16: break
        H[:]=0;g[:]=0
        for part in range(2):
            RR,CC,DD=(R,C,D) if part==0 else (ER,EC,ED)
            a=0;K=len(RR)
            while a<K:
                b=a
                while b<K and RR[b]==RR[a]: b+=1
                r=RR[a]
                if part==0: res=G[r]-delta;m=own[r]
                else: res=E[r];m=r
                if part==1 or res<0:
                    W=eps/(w[m]+eps)**2 if eps>0 else 1.0
                    for i in range(a,b):
                        g[CC[i]]+=W*DD[i]*res
                        for j in range(a,b): H[CC[i],CC[j]]+=W*DD[i]*DD[j]
                a=b
        s=0.0
        for i in range(nv): s+=H[i,i]
        s=s/nv+1e-12; ok=False
        for _ in range(8):
            A=H.copy()
            for i in range(nv): A[i,i]+=lam*(s+H[i,i])
            dz=-np.linalg.solve(A,g); mx=np.abs(dz).max()
            if mx>1: dz/=mx
            z2=z+dz
            for i in range(ot,ot+nx): z2[i]=min(.98,max(.02,z2[i]))
            for i in range(n1+n2): z2[3*i+1]=max(.05,z2[3*i+1])
            w2,G2,R2,C2,D2,own2,E2,ER2,EC2,ED2=resid(n1,n2,nx,pat,z2,delta);c2=cost(w2,eps)
            if c2<c: ok=True;lam=max(lam*.2,1e-9);break
            lam*=5
        if not ok: break
        small=c-c2<1e-4*c and it>8
        z=z2;w=w2;c=c2;G=G2;R=R2;C=C2;D=D2;own=own2;E=E2;ER=ER2;EC=EC2;ED=ED2
        if small: break
    return z,w,c
@njit(cache=True)
def good(n1,n2,nx,pat,z):
    # members of the pattern that hold: move v to F_x=0 is done by the exact test; here a quick test
    w,*_=resid(n1,n2,nx,pat,z,0.0); return w<1e-14
@njit(cache=True)
def rstart(n1,n2,nx,M):
    o=3*(n1+n2);z=np.zeros(o+2*nx+2*M)
    for a in range(n1+n2):
        z[3*a]=np.random.normal();z[3*a+1]=.05+abs(np.random.normal());z[3*a+2]=np.random.random()
    for x in range(nx): z[o+x]=.1+.8*np.random.random();z[o+nx+x]=.3*np.random.random()
    for m in range(2*M): z[o+2*nx+m]=np.random.normal()
    return z
@njit(cache=True)
def hop(n1,n2,nx,pat,z,delta,eps,hops,iters):
    """several kicks from the best state; returns best state, number of members that hold"""
    M=len(pat);o=3*(n1+n2);ov=o+2*nx
    z,w,c=lm(n1,n2,nx,pat,z,delta,eps,iters);k=(w<delta*delta*.1).sum()
    for h in range(hops):
        if k==M: break
        y=z.copy();r=np.random.random()
        if r<.3:
            a=np.random.randint(n1+n2)
            for u in range(3): y[3*a+u]+=np.random.normal()*.7
        elif r<.5:
            s=10**np.random.uniform(-2.,0.)
            for u in range(o): y[u]+=s*np.random.normal()
        elif r<.65:
            a=np.random.randint(nx);y[o+a]=.05+.9*np.random.random();y[o+nx+a]+=.3*np.random.normal()
        s=10**np.random.uniform(-1.5,.3)
        for m in range(M):
            if w[m]>delta*delta*.1:
                for u in range(2): y[ov+2*m+u]=y[ov+2*m+u]+np.random.normal()*s*3
            elif r>.65:
                for u in range(2): y[ov+2*m+u]+=np.random.normal()*s
        y,w2,c2=lm(n1,n2,nx,pat,y,delta,eps,iters);k2=(w2<delta*delta*.1).sum()
        if c2<=c*1.02+1e-9: 
            z=y;w=w2;c=c2;k=k2
    return z,w,c,k
@njit(cache=True)
def seed(s): np.random.seed(s)
