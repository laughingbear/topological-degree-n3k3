# exact check of Lemma N etc. Max convention. Row j: K = max_a (p_a + tau_a q_j).y, hub x: (w_x + sig_x q_j).y ; chart y=(x1,h,e), e=+1 or -1
import random,sys
from fractions import Fraction as F
def rows(Q,e):
    # q=(0,q2,q3): intervals of h where q2*h+e*q3 max ; returns bounded rows (j,lo,hi)
    out=[]
    for j,q in enumerate(Q):
        lo=None;hi=None;ok=True
        for i,r in enumerate(Q):
            if i==j: continue
            d=q[1]-r[1]; c=e*(q[2]-r[2])
            if d==0:
                if c<=0: ok=False
                continue
            z=F(-c)/d
            if d>0: lo=z if lo is None else max(lo,z)
            else: hi=z if hi is None else min(hi,z)
        if ok and lo is not None and hi is not None and lo<hi: out.append((j,lo,hi))
    return out
def pieces(P,tau,Q,W,sig,e,side):
    """side=+1 right, -1 left. returns dict row->list (hub, m, [a active with a witness (x1,h)])"""
    res={}
    n=len(P); order=sorted(range(n),key=lambda a:P[a][0]); idx={a:i+1 for i,a in enumerate(order)}
    for j,lo,hi in rows(Q,e):
        q=Q[j]; PP=[[P[a][k]+tau[a]*q[k] for k in range(3)] for a in range(n)]
        WW=[[W[x][k]+sig[x]*q[k] for k in range(3)] for x in range(len(W))]
        L=[]
        for x,w in enumerate(WW):
            R=[];Lf=[]
            for a,p in enumerate(PP):
                d=p[0]-w[0]  # d*x1 <= (w2-p2)h+e(w3-p3)
                s=F(w[1]-p[1])/d; c=F(e*(w[2]-p[2]))/d
                (R if d>0 else Lf).append((s,c,a))
            if side>0: S,O=R,Lf
            else: S,O=[(-s,-c,a) for s,c,a in Lf],[(-s,-c,a) for s,c,a in R]
            if not S: continue
            # lower envelope of S on [lo,hi]
            def ev(T,h,f): return f(s*h+c for s,c,a in T)
            if O and (ev(S,lo,min)<ev(O,lo,max) or ev(S,hi,min)<ev(O,hi,max)): continue
            env=[];h=lo
            cur=min(S,key=lambda t:(t[0]*h+t[1],t[0]))
            while True:
                nx=None
                for t in S:
                    if t[0]<cur[0]:
                        z=(t[1]-cur[1])/(cur[0]-t[0])
                        if z>h and (nx is None or (z,t[0])<(nx[0],nx[1][0])): nx=(z,t)
                        elif z==h: raise Exception('tie')
                if nx is None or nx[0]>=hi: env.append((cur,h,hi));break
                env.append((cur,h,nx[0]));h,cur=nx
            vis=True
            for x2,w2 in enumerate(WW):
                if x2==x: continue
                g=lambda h,t:(w[0]-w2[0])*side*(t[0]*h+t[1])+(w[1]-w2[1])*h+e*(w[2]-w2[2])
                for t,h0,h1 in env:
                    if g(h0,t)<0 or g(h1,t)<0 or (g(h0,t)==0 and h0>lo) or (g(h0,t)==0 and g(h1,t)==0): vis=False;break
                if not vis:break
            if not vis: continue
            m=sum(1 for p in P if p[0]<w[0])
            L.append((x,m,[(idx[t[2]],t[2],(side*(t[0]*(h0+h1)/2+t[1]),(h0+h1)/2)) for t,h0,h1 in env]))
        res[j]=L
    return res
def check(P,tau,Q,W,sig,st,verify=False):
    n=len(P)
    for side in(1,-1):
        tot=0; best={}
        for e in(1,-1):
            for j,L in pieces(P,tau,Q,W,sig,e,side).items():
                if side>0: M=sorted(m for x,m,_ in L)
                else: M=sorted(n-m for x,m,_ in L) # mirror
                st['rows']+=1; st['full']+=len(L); st['multi']+=len(L)>1
                if len(set(M))<len(M): st['bad2b']+=1; continue
                s=0
                for x,m,A in L:
                    mm=m if side>0 else n-m
                    nxt=min([k for k in M if k>mm],default=n)
                    rs=[(c if side>0 else n+1-c)-mm for c,a,_ in A]
                    st['mem']+=len(A); st['tightN']+= (max(rs)==nxt-mm and nxt<n)
                    if min(rs)<1 or max(rs)>nxt-mm: st['badN']+=1
                    s+=max(rs)
                    if verify:
                        for c,a,(x1,h) in A: ver(P,tau,Q,W,sig,(x1,h,F(e)),a,j,x,st)
                if s>n: st['badsum']+=1
                tot+=s
        if tot>n*len(Q): st['badtot']+=1
def ver(P,tau,Q,W,sig,y,a,j,x,st):
    # U3, min convention, eta=-y. tau_a = T-a2, sig_x=T-t_x -> a2=T-tau, ratio t_x = T-sig ; T=5
    T=5; eta=[-v for v in y]; dot=lambda u:sum(s*t for s,t in zip(u,eta))
    HB=min(dot(q) for q in Q); y2=-HB
    y1=-min(dot(P[i])+(T-tau[i])*y2 for i in range(len(P)))
    va=[y1+(T-tau[i])*y2+dot(P[i]) for i in range(len(P))]; vb=[y2+dot(q) for q in Q]
    vx=[y1+(T-sig[i])*y2+dot(W[i]) for i in range(len(W))]
    ok=all((v==0) if i==a else v>0 for i,v in enumerate(va)) and all((v==0) if i==j else v>0 for i,v in enumerate(vb)) and all((v==0) if i==x else v>0 for i,v in enumerate(vx))
    st['face_ok' if ok else 'face_BAD']+=1
def inst(rng,n,nq,N,mode):
    G=10**6; r=lambda s:F(rng.randint(-G,G),G)*s
    sc=rng.choice([1,1,F(1,3),3])
    P=[(r(sc),r(1),r(1)) for _ in range(n)]
    if rng.random()<.5: # points near a sphere
        P=[]
        while len(P)<n:
            v=(r(1),r(1),r(1)); d=float(sum(x*x for x in v))**.5
            if .1<d<1: P.append(tuple(F(int(float(x)/d*G),G) for x in v))
    Q=[]
    import math
    for _ in range(nq):
        t=rng.random()*6.283; Q.append((F(0),F(int(math.cos(t)*G),G),F(int(math.sin(t)*G),G)))
    if mode=='m3': tau=[F(1)]*n
    elif mode in('bent','ratios'): tau=[F(rng.randint(1,3000),1000) for _ in range(n)]
    else: tau=[F(rng.randint(-3000,3000),1000) for _ in range(n)]
    lam=min(tau)
    sig=[F(0)]*N
    if mode=='ratios': sig=[lam-F(rng.randint(1,2000),1000) for _ in range(N)]
    W=[]
    eps=rng.choice([F(1,100),F(1,20),F(1,5)])
    for x in range(N):
        y=(r(1),r(1),r(1)); d=lambda u:sum(s*t for s,t in zip(u,y))
        q=max(Q,key=d) ; a=max(range(n),key=lambda i:d(P[i])+tau[i]*d(q))
        nn=float(d(y))**.5+1e-9
        W.append(tuple(P[a][k]+(tau[a]-sig[x])*q[k]+eps*rng.randint(1,1000)/1000*F(int(float(y[k])/nn*G),G)+r(F(1,10**4)) for k in range(3)))
    return P,tau,Q,W,sig
if __name__=='__main__':
    from collections import Counter
    import time
    for mode in('m3','bent','ratios','control'):
        st=Counter({k:0 for k in('bad2b','badN','badsum','badtot','face_BAD')});rng=random.Random(7);t0=time.time();k=0
        while time.time()-t0<22:
            k+=1
            I=inst(rng,rng.randint(4,14),rng.randint(4,9),rng.randint(3,14),mode)
            try: check(*I,st,verify=True)
            except Exception as ex:
                if str(ex)!='tie': raise
                st['tie']+=1
        print(mode,k,dict(st),flush=True)
