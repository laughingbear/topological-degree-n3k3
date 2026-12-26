# (PP): exact enumeration of all possible members; tests Theorem 3 (3n-2), Prop S, Lemma 3, hub order
from fractions import Fraction as Fr
import random,sys,time
def seg(eq,ineqs):
    """line a.v+c=0; open conditions a'.v+c'>0 -> (nonempty, lo, hi, point0, dir)"""
    a,b,c=eq
    if a==0 and b==0: return None
    d=(-b,a); s=Fr(1,a*a+b*b) if isinstance(a,int) and isinstance(b,int) else 1/(a*a+b*b); p0=(-a*c*s,-b*c*s)
    return clip(p0,d,ineqs,True)
def clip(p0,d,ineqs,strict):
    lo=hi=None
    for (a,b,c) in ineqs:
        k=a*d[0]+b*d[1]; v=a*p0[0]+b*p0[1]+c
        if k==0:
            if v<0 or (strict and v==0): return None
        else:
            t=-v/k
            if k>0: lo=t if lo is None else max(lo,t)
            else: hi=t if hi is None else min(hi,t)
    if lo is not None and hi is not None and (lo>hi or (strict and lo==hi)): return None
    return p0,d,lo,hi
sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def allmembers(P,Q,X):
    n=len(P); out=[]
    for i,p in enumerate(P):
        Ip=[sub(r,p) for k,r in enumerate(P) if k!=i]
        for j,q in enumerate(Q):
            Iq=[sub(r,q) for k,r in enumerate(Q) if k!=j]
            for x,(t,h) in enumerate(X):
                F=tuple(a+t*b for a,b in zip(p,q)); F=(F[0],F[1],F[2]-h)
                I=[(-(p[0]+s*q[0]),-(p[1]+s*q[1]),-(p[2]+s*q[2]-g)) for k,(s,g) in enumerate(X) if k!=x]
                if seg(F,Ip+Iq+I): out.append((i,j,x))
    return out
def ringborders(X):
    # sides of Pi in order of u: returns list (hub, a, b); a None = -inf
    # pi(u)=min (h-u)/t : slope -1/t, larger t first
    idx=sorted(range(len(X)),key=lambda k:-X[k][0]); st=[]
    cross=lambda k,l:( X[k][1]/Fr(X[k][0])-X[l][1]/Fr(X[l][0]))/(1/Fr(X[k][0])-1/Fr(X[l][0]))
    for k in idx:
        while st:
            u=cross(st[-1][0],k)
            if st[-1][1] is not None and u<=st[-1][1]: st.pop()
            else: break
        st.append([k,cross(st[-1][0],k) if st else None])
    return [(k,a,st[i+1][1] if i+1<len(st) else None) for i,(k,a) in enumerate(st)]
def sf(P,u):
    c=0
    for i,p in enumerate(P):
        a,b,e=p
        if a==0 and b==0:
            raise ValueError
        s=1/Fr(a*a+b*b); p0=(-a*(e-u)*s,-b*(e-u)*s)
        if clip(p0,(-b,a),[sub(r,p) for k,r in enumerate(P) if k!=i],False): c+=1
    return c
def solve(e1,e2):
    d=e1[0]*e2[1]-e1[1]*e2[0]
    if d==0: return None
    return (Fr(-e1[2]*e2[1]+e1[1]*e2[2])/d,Fr(-e1[0]*e2[2]+e1[2]*e2[0])/d)
def ev(p,v): return p[0]*v[0]+p[1]*v[1]+p[2]
def isf(P,ids,v):
    m=min(ev(p,v) for p in P); return all(ev(P[i],v)==m for i in ids)
def inst(rng,n,kind):
    r=lambda k:rng.randint(-k,k)
    def pc(k): # tangent-plane like pieces of a concave function so that most are used
        while 1:
            a,b=r(k),r(k)
            if (a,b)!=(0,0): return (a,b,(a*a+b*b)//2+r(3))
    if kind==1: P=[(a,0,a*a//2+r(3)) for a in rng.sample([z for z in range(-12,13) if z],n)]
    else: P=[pc(12) for _ in range(n)]
    Q=[pc(12) for _ in range(n)]
    if kind==2: # same shape in two frames
        P=[(a,b//3 or 1,(a*a+3*b*b)//8+r(3)) for a,b,_ in P]; Q=[(a//3 or 1,b,(3*a*a+b*b)//8+r(3)) for a,b,_ in Q]
    P=list(dict.fromkeys(P));Q=list(dict.fromkeys(Q))
    c=rng.choice([20,40,80]); X=set()
    # tangents to u^2+v^2=c^2 in the positive quadrant shifted so rings lie in range of f,g
    s0,s1=rng.randint(5,60),rng.randint(5,60)
    for k in range(n):
        m=Fr(rng.randint(1,40),rng.randint(1,40)); n2=Fr(int(((1+m*m)**.5 if True else 0)*1000),1000)
        X.add((m,c*n2-s0-m*s1))
    X=list({t:(t,h) for t,h in X}.values())
    return P,Q,X
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1])); t0=time.time(); st=dict(n=0,members=0,vS=0,vT3=0,vL3=0,skip=0); mr=[0,0,0]; big=0
    while time.time()-t0<float(sys.argv[2]):
        n=rng.randint(2,7); kind=rng.randint(0,2); P,Q,X=inst(rng,n,kind)
        n=max(len(P),len(Q),len(X)); M=allmembers(P,Q,X)
        px=len({(i,x) for i,j,x in M}); qx=len({(j,x) for i,j,x in M}); st['n']+=1; st['members']+=len(M); big=max(big,len(M))
        R=ringborders(X); nr=len(X)
        A=len(P)+min(len(P),sum(1 for _ in P)); b=2*len(P)+sum(sf(P,a) for k,a,_ in R[1:])
        if px>b: st['vS']+=1
        if b: mr[0]=max(mr[0],px/b)
        if kind==1:
            b3=len(P)+2*len(X)-2
            if px>max(b3,1) : st['vT3']+=1
            mr[1]=max(mr[1],px/max(b3,1))
        # Lemma 3
        t=dict((k,X[k]) for k in range(len(X))); Lam=set(); Zf=set()
        for (k,a,bb),(l,a2,_) in zip(R,R[1:]):
            w=(X[k][1]-a2)/X[k][0]
            for i,p in enumerate(P):
                for j,q in enumerate(Q):
                    v=solve((p[0],p[1],p[2]-a2),(q[0],q[1],q[2]-w))
                    if v and isf(P,[i],v) and isf(Q,[j],v): Lam.add((a2,v))
        for i in range(len(P)):
            for i2 in range(i):
                for j,q in enumerate(Q):
                    for (k,a,bb) in R:
                        T,H=X[k]; p=P[i]
                        v=solve(sub(p,P[i2]),(p[0]+T*q[0],p[1]+T*q[1],p[2]+T*q[2]-H))
                        if v and isf(P,[i,i2],v) and isf(Q,[j],v):
                            f=ev(p,v)
                            if (a is None or f>a) and (bb is None or f<bb): Zf.add(v)
        b2=len(Lam)+len(X)+len(Zf)
        if px>b2: st['vL3']+=1
        mr[2]=max(mr[2],px/b2)
    print(st,"max ratios S,T3,L3",[round(float(z),3) for z in mr],"most members",big)
