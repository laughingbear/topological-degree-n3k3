# Search for families in (PP): fixed pattern, repeated linear programs. FLOAT; the exact test is in exact.py
# variables: p (n,3), q (n,3), tau (nx), h (nx), v (M,2). hub x: (1-tau) f + tau g = h
import numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from numba import njit

@njit(cache=True)
def build(np_, nq, nx, pat, z):
    M=pat.shape[0]; op=0; oq=3*np_; ot=oq+3*nq; oh=ot+nx; ov=oh+nx
    maxr=M*(np_+nq+nx-3); 
    G=np.zeros(maxr); R=np.zeros(maxr*10,np.int64); C=np.zeros(maxr*10,np.int64); D=np.zeros(maxr*10); own=np.zeros(maxr,np.int64)
    E=np.zeros(M); ER=np.zeros(M*10,np.int64); EC=np.zeros(M*10,np.int64); ED=np.zeros(M*10)
    r=0;k=0;ke=0
    for m in range(M):
        i,j,x=pat[m]; vx=z[ov+2*m]; vy=z[ov+2*m+1]
        for (o,N,a) in ((op,np_,i),(oq,nq,j)):
            A=o+3*a
            for b in range(N):
                if b==a: continue
                B=o+3*b
                G[r]=(z[B]-z[A])*vx+(z[B+1]-z[A+1])*vy+z[B+2]-z[A+2]; own[r]=m
                for (c,d) in ((B,vx),(B+1,vy),(B+2,1.0),(A,-vx),(A+1,-vy),(A+2,-1.0),(ov+2*m,z[B]-z[A]),(ov+2*m+1,z[B+1]-z[A+1])):
                    R[k]=r;C[k]=c;D[k]=d;k+=1
                r+=1
        A=op+3*i;B=oq+3*j
        al=z[A]*vx+z[A+1]*vy+z[A+2]; be=z[B]*vx+z[B+1]*vy+z[B+2]
        for y in range(nx):
            t=z[ot+y]; val=z[oh+y]-(1-t)*al-t*be
            L=((oh+y,1.0),(ot+y,al-be),(A,-(1-t)*vx),(A+1,-(1-t)*vy),(A+2,-(1-t)),(B,-t*vx),(B+1,-t*vy),(B+2,-t),
               (ov+2*m,-(1-t)*z[A]-t*z[B]),(ov+2*m+1,-(1-t)*z[A+1]-t*z[B+1]))
            if y==x:
                E[m]=val
                for (c,d) in L: ER[ke]=m;EC[ke]=c;ED[ke]=d;ke+=1
            else:
                G[r]=val;own[r]=m
                for (c,d) in L: R[k]=r;C[k]=c;D[k]=d;k+=1
                r+=1
    return G,R[:k],C[:k],D[:k],own,E,ER,EC,ED

def viol(np_,nq,nx,pat,z,delta):
    G,_,_,_,own,E,*_=build(np_,nq,nx,pat,z)
    w=np.abs(E).copy(); np.maximum.at(w,own,delta-G); return np.maximum(w,0)

def start(np_,nq,nx,pat,rng):
    M=len(pat); T=np.sort(rng.uniform(.1,.9,nx))
    p=np.c_[rng.normal(size=(np_,2))*.5,np.zeros(np_)]; q=np.c_[rng.normal(size=(nq,2))*.5,np.zeros(nq)]
    v=rng.uniform(-1,1,(M,2))
    p[:,2]=rng.uniform(0,.5,np_); q[:,2]=rng.uniform(0,.5,nq)
    # hubs in order: sides of a convex region, tangent lines of a quarter circle
    h=np.sqrt(T**2+(1-T)**2)*rng.uniform(.0,.4)+rng.uniform(-.2,.2)
    return np.concatenate([p.ravel(),q.ravel(),T,h,v.ravel()])

def solve(np_,nq,nx,pat,rng,z=None,delta=.01,iters=60,tr=.3,eps=.02,rew=True):
    pat=np.asarray(pat,np.int64); M=len(pat); nv=3*np_+3*nq+2*nx+2*M
    if z is None: z=start(np_,nq,nx,pat,rng)
    lo=np.full(nv,-3.);hi=np.full(nv,3.); ot=3*np_+3*nq; lo[ot:ot+nx]=.02;hi[ot:ot+nx]=.98
    z=np.clip(z,lo,hi)
    w=viol(np_,nq,nx,pat,z,delta)
    for it in range(iters):
        W=1/(w+eps) if rew else np.ones(M)
        cur=(W*w).sum()
        if w.max()<1e-9: break
        G,R,C,D,own,E,ER,EC,ED=build(np_,nq,nx,pat,z); r=len(G)
        # G + J dz + s_own >= delta ; |E + JE dz| <= s
        rows=np.concatenate([R,np.arange(r),r+ER,r+np.arange(M),r+M+ER,r+M+np.arange(M)])
        cols=np.concatenate([C,nv+own,EC,nv+np.arange(M),EC,nv+np.arange(M)])
        dat=np.concatenate([-D,-np.ones(r),ED,-np.ones(M),-ED,-np.ones(M)])
        A=csr_matrix((dat,(rows,cols)),shape=(r+2*M,nv+M)); b=np.concatenate([G-delta,-E,E])
        ok=False
        for _ in range(4):
            bd=np.c_[np.concatenate([np.maximum(lo-z,-tr),np.zeros(M)]),np.concatenate([np.minimum(hi-z,tr),np.full(M,np.inf)])]
            s=linprog(np.concatenate([np.zeros(nv),W]),A_ub=A,b_ub=b,bounds=bd,method='highs')
            if s.x is None: tr*=.3; continue
            z2=z+s.x[:nv]; w2=viol(np_,nq,nx,pat,z2,delta); new=(W*w2).sum()
            if new<cur-1e-7*max(1,cur): 
                if new<cur-.5*(cur-s.fun): tr=min(1,tr*1.6)
                else: tr*=.7
                ok=True;break
            tr*=.25
        if not ok: break
        done=cur-new<1e-4*cur
        z,w=z2,w2
        if done and it>10: break
    return z,w
