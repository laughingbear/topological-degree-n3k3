# Lemma T' (crossing form) test, FLOAT exploration for the crossing count; lk from the certified-float code.
# K,L: fine geodesic polygons sampling smooth curves (th1,th2,rho)(t).  Count torus crossings of the vertex polylines,
# eps = sign det(t_K,t_L) in (th1,th2), split by rho_K<rho_L (below) / > (above).  Compare lk with ad-N_below, bc+N_above.
import sys, math, numpy as np
sys.path.insert(0,'lk'); from lkw import Poly, lk
TWO=2*math.pi
def curve(cls,f1,f2,h,N):
    a,b=cls; t=np.arange(N)*TWO/N
    th1=a*t+f1(t); th2=b*t+f2(t); r=h(t)
    zr=1/np.sqrt(1+np.exp(-2*r)); wr=1/np.sqrt(1+np.exp(2*r))
    X=np.stack([zr*np.cos(th1),zr*np.sin(th1),wr*np.cos(th2),wr*np.sin(th2)],1)
    return X,th1,th2,r
def crossings(A,B):
    # A,B=(th1,th2,rho) arrays (lifted, closed with class shift).  segment-segment intersections on the torus
    a1,a2,ar=A; b1,b2,br=B
    def segs(u,v,r):
        u2=np.append(u,u[0]+(u[-1]-u[-2]+u[1]-u[0])*0+ (u[0]+TWO*round((u[-1]-u[0])/TWO) - u[0] if False else 0))
        return None
    out=[]
    NA=len(a1); NB=len(b1)
    # build closed lifted polylines: next point of last vertex = first vertex + class*2pi
    def close(u,cls): return np.append(u,u[0]+cls*TWO)
    return out
def run(clsK,clsL,fK,fL,N=1200,label=''):
    XK,k1,k2,kr=curve(clsK,*fK,N); XL,l1,l2,lr=curve(clsL,*fL,N)
    K=Poly(XK,[(4*j+1,0) for j in range(N)],10**9); L=Poly(XL,[(4*j+3,0) for j in range(N)],10**9)
    val=lk(K,L)
    # closed lifted polylines
    K1=np.append(k1,k1[0]+clsK[0]*TWO); K2=np.append(k2,k2[0]+clsK[1]*TWO); KR=np.append(kr,kr[0])
    L1=np.append(l1,l1[0]+clsL[0]*TWO); L2=np.append(l2,l2[0]+clsL[1]*TWO); LR=np.append(lr,lr[0])
    P0=np.stack([K1[:-1],K2[:-1]],1); dP=np.stack([np.diff(K1),np.diff(K2)],1)
    Q0=np.stack([L1[:-1],L2[:-1]],1); dQ=np.stack([np.diff(L1),np.diff(L2)],1)
    Nb=0; Na=0; ncr=0; minsep=9
    for i in range(N):
        p=P0[i]; d=dP[i]
        # translate q0 into window near p
        rel=Q0-p; rel=(rel+math.pi)%TWO-math.pi
        den=d[0]*dQ[:,1]-d[1]*dQ[:,0]
        # solve p + s d = q + u e  -> s d - u e = rel
        s=(rel[:,0]*dQ[:,1]-rel[:,1]*dQ[:,0])/den
        u=(rel[:,0]*d[1]-rel[:,1]*d[0])/den
        hit=np.where((s>=0)&(s<1)&(u>=0)&(u<1))[0]
        for j in hit:
            ncr+=1; eps=np.sign(den[j])
            rk=KR[i]+s[j]*(KR[i+1]-KR[i]); rl=LR[j]+u[j]*(LR[j+1]-LR[j]); minsep=min(minsep,abs(rk-rl))
            if rk<rl: Nb+=eps
            else: Na+=eps
    a,b=clsK; c,d=clsL
    print('%-28s K%s L%s lk=%d  ad=%d bc=%d crossings=%d N_below=%+d N_above=%+d  ad-Nb=%d bc+Na=%d  min|drho|=%.2f  %s'%(
        label,clsK,clsL,val,a*d,b*c,ncr,Nb,Na,a*d-Nb,b*c+Na,minsep,'OK' if val==a*d-Nb==b*c+Na else 'MISMATCH'))
s,c=np.sin,np.cos
tests=[
 ((1,0),(0,1),(lambda t:0*t,lambda t:0.3*s(t),lambda t:0.5+0*t),(lambda t:0.4*s(2*t)+0.13,lambda t:0*t+0.071,lambda t:-0.5+0*t),'K above L'),
 ((1,0),(0,1),(lambda t:0*t,lambda t:0.3*s(t),lambda t:-0.5+0*t),(lambda t:0.4*s(2*t)+0.13,lambda t:0*t+0.071,lambda t:0.5+0*t),'K below L'),
 ((2,1),(1,3),(lambda t:0.2*s(3*t),lambda t:0.1*c(t),lambda t:1.2*s(t)),(lambda t:0.3+0*t,lambda t:0.7+0.2*s(2*t),lambda t:0.9*c(2*t)),'mixed heights'),
 ((3,1),(1,2),(lambda t:0*t,lambda t:0.3*s(2*t),lambda t:0.8*s(5*t)),(lambda t:1.0+0.1*c(t),lambda t:0.4+0*t,lambda t:0.6*c(3*t+0.3)),'mixed heights 2'),
 ((1,2),(2,1),(lambda t:0*t,lambda t:0*t,lambda t:1.5*s(t)),(lambda t:0.5+0*t,lambda t:1.1+0*t,lambda t:-1.0*s(2*t)+0.2),'mixed 3'),
 ((2,3),(3,1),(lambda t:0.1*s(t),lambda t:0*t,lambda t:0.7*c(4*t)),(lambda t:0.2+0*t,lambda t:0.5*s(t),lambda t:0.9*s(3*t)),'mixed 4'),
 ((1,-1),(1,1),(lambda t:0*t,lambda t:0*t,lambda t:0.9*s(2*t)),(lambda t:0.7+0*t,lambda t:0.3+0*t,lambda t:0.8*c(t)),'negative class'),
]
for cK,cL,fK,fL,lab in tests: run(cK,cL,fK,fL,label=lab)
import random
rng=random.Random(7)
for trial in range(12):
    cK=(rng.randint(1,3),rng.randint(-3,3)); cL=(rng.randint(1,3),rng.randint(-3,3))
    A=[rng.uniform(-.3,.3) for _ in range(8)]
    fK=(lambda t,A=A:A[0]*s(t)+0.01,lambda t,A=A:A[1]*c(2*t)+0.02,lambda t,A=A:3*A[2]*s(3*t+1)+A[3])
    fL=(lambda t,A=A:A[4]*c(t)+0.77,lambda t,A=A:A[5]*s(t)+1.31,lambda t,A=A:3*A[6]*c(2*t+.5)+A[7])
    try: run(cK,cL,fK,fL,N=1500,label='random %d'%trial)
    except Exception as e: print('random',trial,cK,cL,'skipped:',e)
