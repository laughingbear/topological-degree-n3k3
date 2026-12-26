# exact: exchange of p's and hubs for K=3; the result is tested as a (PP) configuration from the definition
from chk import *
def member2(P,Q,X,k,j,x):
    p,q=P[k],Q[j]; t,h=X[x]; a,b,c=(p[i]+t*q[i] for i in range(3)); c-=h
    if a==0==b: return None
    n=a*a+b*b; base=(-c*a/n,-c*b/n); d=(-b,a); lo=hi=None
    cons=[tuple(P[i][m]-p[m] for m in range(3)) for i in range(len(P)) if i!=k]+[tuple(Q[i][m]-q[m] for m in range(3)) for i in range(len(Q)) if i!=j]
    for y,(ty,hy) in enumerate(X):
        if y!=x: g=[-(p[m]+ty*q[m]) for m in range(3)]; g[2]+=hy; cons.append(tuple(g))
    for g in cons:
        A=g[0]*d[0]+g[1]*d[1];Bv=ev(g,base)
        if A==0:
            if Bv<=0:return None
        elif A>0: lo=-Bv/A if lo is None else max(lo,-Bv/A)
        else: hi=-Bv/A if hi is None else min(hi,-Bv/A)
    return None if lo is not None and hi is not None and lo>=hi else True
def Zof(P):
    p,r,s=P; A=[p[i]-r[i] for i in range(3)];Bb=[p[i]-s[i] for i in range(3)]; D=A[0]*Bb[1]-A[1]*Bb[0]
    return ((-A[2]*Bb[1]+A[1]*Bb[2])/D,(-A[0]*Bb[2]+A[2]*Bb[0])/D)
if __name__=='__main__':
  print('-----')
  for i in (5,11,12,13):
    P,Q,X=load(B+'h10-build/p3/m34_%d.txt'%i); T=track(P,Q,X); pts=[v for v in T.values() if v]; Z=Zof(P); z0=ev(P[0],Z)
    mlo=max(-p[0]/p[1] for p in P); mhi=min(-q[0]/q[1] for q in Q)
    best=None
    for sg in (1,-1):
        lo,hi=mlo,mhi
        for v in pts:
            a,b=v[0]-Z[0],v[1]-Z[1];A_=-sg*a;B_=sg*b
            if A_>0: lo=max(lo,-B_/A_)
            elif A_<0: hi=min(hi,-B_/A_)
        if lo<hi: best=(sg,(lo+hi)/2)
    sg,m=best
    # new coordinates: y1'=y1, y2'=w1+m w2, w1'=y2, w2'=w(Z)-z0 y1, w0'=sg*(+-)w2
    for s2 in (1,-1):
        P2=[(t,h-z0,F(0)) for t,h in X]
        Q2=[tuple(c/(q[0]+m*q[1]) for c in (F(1),ev(q,Z),s2*q[1])) for q in Q]
        X2=[(p[0]+m*p[1],s2*p[1]) for p in P]
        # sign convention of (PP): y=(-f,-g,v,1): vector (1,0,p) <-> piece p ; here y>0 on others means p'(v)>p(v); hub (1,t,0,0,h): h-f-tg>0
        n=[(k,x) for k in range(3) for x in range(4) if member2(P2,Q2,X2,x,k+x,k)]
        sp=[p[1]/p[0] for p in P2]; sq=[q[1]/q[0] for q in Q2]
        print(i,'side',s2,'members after exchange',len(n),'t>0',all(x[0]>0 for x in X2),'signs(+) possible',max(sq)<min(sp) or max(sp)<min(sq))
