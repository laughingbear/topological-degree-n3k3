"""Exact pencil page-cells for tip k and exact cyclic DP over (cell, side) for G = min (sum P + tau-term + beta*m) - x."""
import sys, json, random, functools; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rq import det4, sg, dot, add, sc, lk, Deg, cross3
R1=(3,-7,11,5); R2=(-2,13,1,-9); A_=(1,2,-3,7); B_=(5,-1,4,2)
def half(u): return 0 if (u[1]>0 or (u[1]==0 and u[0]>0)) else 1
def cmp_ang(u,v):
    hu,hv=half(u),half(v)
    if hu!=hv: return hu-hv
    c=u[0]*v[1]-u[1]*v[0]
    return -1 if c>0 else (1 if c<0 else 0)
def page_cells(H,k):
    n=len(H); vk,vk1=H[k],H[(k+1)%n]
    f=lambda y:(det4(vk,vk1,R1,y),det4(vk,vk1,R2,y))
    a,b=f(A_),f(B_); dab=a[0]*b[1]-a[1]*b[0]; assert dab!=0
    rays=[]
    for l in range(n):
        if l in (k,(k+1)%n): continue
        u=f(H[l]); assert u!=(0,0); rays+= [u,(-u[0],-u[1])]
    rays.sort(key=functools.cmp_to_key(cmp_ang))
    for i in range(len(rays)): assert cmp_ang(rays[i],rays[(i+1)%len(rays)])!=0, 'tie'
    ws=[]
    for i in range(len(rays)):
        u,v=rays[i],rays[(i+1)%len(rays)]
        # normalise lengths roughly is not needed: u+v strictly between (angle<pi)
        d=(u[0]*abs(v[0])+0, 0) # placeholder
        d=(u[0]+v[0],u[1]+v[1])
        cdb=d[0]*b[1]-d[1]*b[0]; cad=a[0]*d[1]-a[1]*d[0]
        w=tuple(sg(dab)*(cdb*x+cad*y) for x,y in zip(A_,B_))
        assert cmp_ang(u,f(w))<0 and cmp_ang(f(w),v)<0 or i==len(rays)-1
        ws.append(w)
    return ws, rays
def tip_data(H,k,w):
    n=len(H); V=lambda i:H[i%n]
    D=lambda y: det4(V(k),w,V(k+1),y)
    X=(3,-7,11,5); den=sg(det4(V(k),V(k+1),w,X))
    P=0; Pm=0
    for l in range(n):
        if l%n in ((k-1)%n,k%n,(k+1)%n): continue
        d0,d1=D(V(l)),D(V(l+1))
        if d0==0 or d1==0: raise Deg
        if d0*d1<0:
            c=add(sc(abs(d1),V(l)),sc(abs(d0),V(l+1)))
            t=sg(det4(V(k),V(k+1),c,X))*den
            if t==0: raise Deg
            e=sg(det4(V(k),V(k+1),V(l),V(l+1)))
            if e>0 and t>0: P+=1
    return P, sg(D(V(k-1))), sg(D(V(k+2)))
def exact_G(H, x, beta=1, tau='minus'):
    n=len(H); U=[]
    for k in range(n):
        ws,_=page_cells(H,k); u={}
        for w in ws:
            P,a,b=tip_data(H,k,w)
            t = (1 if (a>0 and b<0) else 0) if tau=='minus' else ((1 if a!=b else 0) if tau=='both' else 0)
            u[(a,b)]=min(u.get((a,b),10**9),P+t)
        U.append(u)
    best=None
    for s0 in U[0]:
        cost={s0:U[0][s0]}
        for k in range(1,n):
            cost={s:min(c+beta*(sp[1]!=s[0]) for sp,c in cost.items())+U[k][s] for s in U[k]}
        tot=min(c+beta*(s[1]!=s0[0]) for s,c in cost.items())
        best=tot if best is None else min(best,tot)
    return best-x, U
def xH(H, seed=5):
    r=random.Random(seed); M=10**12
    K=[tuple(-M*c+r.randint(-10**6,10**6) for c in v) for v in H]
    p=tuple(r.randint(-10**9,10**9) for _ in range(4)); return lk(H,K,p)
