# exact trace of G in signs (+). B521
from fractions import Fraction as Fr
import random,sys,time,itertools
class Tie(Exception): pass
def ev(p,v): return p[0]*v[0]+p[1]*v[1]+p[2]
def start(P,Q,X,h2):
    best=None
    for ix,(t,h) in enumerate(X):
        m=None
        for ip,p in enumerate(P):
            for iq,q in enumerate(Q):
                a=p[0]+t*q[0]; b=p[1]+t*q[1]; c=p[2]+t*q[2]-h
                z=(-(b*h2+c)/a)
                if m is None or z>m[0]: m=(z,ip,iq)
        if best is None or m[0]<best[0]: best=(m[0],m[1],m[2],ix)
    return best
def trace(P,Q,X,H=10**7):
    z,p,q,x=start(P,Q,X,Fr(-H)); v=(z,Fr(-H)); segs=[]
    while True:
        t,h=X[x]; G0=P[p][0]+t*Q[q][0]; G1=P[p][1]+t*Q[q][1]
        d=(-G1/G0,Fr(1))
        f=ev(P[p],v); g=ev(Q[q],v); df=P[p][0]*d[0]+P[p][1]; dg=Q[q][0]*d[0]+Q[q][1]
        assert df>0>dg
        ev_=[]
        for i,r in enumerate(P):
            if i!=p:
                s=r[0]*d[0]+r[1]-df; val=ev(r,v)-f
                if s<0: ev_.append((val/-s,'p',i))
        for i,r in enumerate(Q):
            if i!=q:
                s=r[0]*d[0]+r[1]-dg; val=ev(r,v)-g
                if s<0: ev_.append((val/-s,'q',i))
        for i,(tt,hh) in enumerate(X):
            if i!=x:
                s=df+tt*dg; val=f+tt*g-hh
                if s>0: ev_.append((-val/s,'x',i))
        if not ev_: segs.append((p,q,x,v,None)); return segs
        ev_.sort(key=lambda e:e[0])
        if ev_[0][0]<0 or (len(ev_)>1 and ev_[1][0]==ev_[0][0]): raise Tie
        s,k,i=ev_[0]
        if s==0: raise Tie
        w=(v[0]+s*d[0],v[1]+s)
        segs.append((p,q,x,v,w)); v=w
        if k=='p': p=i
        elif k=='q': q=i
        else: x=i
def runs(w): return sum(1 for i in range(len(w)) if i==0 or w[i]!=w[i-1])
def alt(word,first):   # longest alternating subsequence starting with 'first' (letters 'a','b')
    n=0; need=first
    for c in word:
        if c==need: n+=1; need='b' if need=='a' else 'a'
    return n
def check(P,Q,X,st,wrongside=False):
    S=trace(P,Q,X); st['conf']+=1
    # (ii) monotone, one arc per hub
    hubs=[S[0][2]]
    for s in S[1:]:
        if s[2]!=hubs[-1]: hubs.append(s[2])
    assert len(set(hubs))==len(hubs); st['arc']+=1
    cr=[] # crossings
    for a,b in zip(S,S[1:]):
        v=a[4]
        if a[0]!=b[0]: cr.append(('a',frozenset((a[0],b[0])),v,a[2]))
        elif a[1]!=b[1]: cr.append(('b',frozenset((a[1],b[1])),v,a[2]))
    fs=[ev(P[s[0]],s[3]) for s in S]; gs=[ev(Q[s[1]],s[3]) for s in S]
    assert all(x<y for x,y in zip(fs,fs[1:])) and all(x>y for x,y in zip(gs,gs[1:]))
    FW=sorted({c[1] for c in cr if c[0]=='a'},key=sorted); GW=sorted({c[1] for c in cr if c[0]=='b'},key=sorted)
    assert len(FW)<=max(0,3*len(P)-6 if len(P)>2 else 1) and len(GW)<=max(0,3*len(Q)-6 if len(Q)>2 else 1)
    # convex arc: wall crossed at most twice per hub
    from collections import Counter
    C=Counter((c[0],c[1],c[3]) for c in cr); assert all(k<=2 for k in C.values()); 
    pts=[s[3] for s in S[1:]]
    mids=[]
    for s in S:
        if s[4]: mids.append((s[0],s[1],s[2],((s[3][0]+s[4][0])/2,(s[3][1]+s[4][1])/2)))
    for W in FW:
        ip,ips=sorted(W); wp=[P[ip][i]-P[ips][i] for i in range(3)]
        A=[c[2] for c in cr if c[0]=='a' and c[1]==W]
        for V in GW:
            word=[c[0] for c in cr if c[1]==(W if c[0]=='a' else V)]
            r=runs(word); st['pairs']+=1; st['maxruns']=max(st['maxruns'],r)
            assert r<=10
            # hubs with a before b
            n1=0
            for hx in set(c[3] for c in cr):
                w=''.join(c[0] for c in cr if c[3]==hx and c[1]==(W if c[0]=='a' else V))
                if 'ab' in w or ('a' in w and 'b' in w[w.index('a'):]): n1+=1
            st['maxhub']=max(st['maxhub'],n1); assert n1<=5
        if len(A)>=2 and wp[0]!=0:
            # Lemma 1A for all points b on G, all q active there, and Lemma 2
            for iq in range(len(Q)):
                seq=[(a[1],'a',a) for a in A]
                for m in mids+[(None,c[1],None,c[2]) for c in cr if c[0]=='b']:
                    ok = m[1]==iq if not isinstance(m[1],frozenset) else iq in m[1]
                    if ok:
                        b=m[3]; east=b[0]-(-(wp[1]*b[1]+wp[2])/wp[0])
                        if (east>0)!=wrongside and east!=0:
                            seq.append((b[1],'b',b))
                            if A[0][1]<b[1]<A[-1][1]:
                                u=min(ev(p,b) for p in P)
                                # point z of W with p(z)=u
                                p=P[ip]; det=p[0]*wp[1]-p[1]*wp[0]
                                if det==0: continue
                                z=(((u-p[2])*wp[1]+p[1]*wp[2])/det, (-wp[2]*p[0]-(u-p[2])*wp[0])/det)
                                assert ev(p,z)==u and sum(wp[i]*(z+(1,))[i] for i in range(3))==0
                                st['L1']+=1
                                if not min(ev(q,b) for q in Q)>ev(Q[iq],z): st['L1fail']+=1
                seq.sort(key=lambda s:s[0]); w=[s[1] for s in seq]
                k=alt(w,'a'); st['L2max']=max(st['L2max'],k)
                if k>=5: st['L2fail']+=1
    return S,cr
def rnd(rng,mode,np_,nq,nx):
    R=lambda a,b:Fr(rng.randint(int(a*997),int(b*997)),997)
    P=[];Q=[];X=[]
    if mode==0:
        P=[(R(.1,10),R(.1,10),R(-20,20)) for _ in range(np_)]; Q=[(R(.1,10),-R(.1,10),R(-20,20)) for _ in range(nq)]
    else: # tangent to a concave quadratic near the origin
        s=rng.choice([1,2,5]); c=R(-1,1)*s
        for _ in range(np_):
            x,y=R(-3,3),R(-3,3); a=5*s-s*x-c*y/2; b=5*s-c*x/2-s*y; 
            P.append((max(a,Fr(1,50))+R(0,.01),max(b,Fr(1,50))+R(0,.01),(s*x*x+c*x*y+s*y*y)/2))
        for _ in range(nq):
            x,y=R(-3,3),R(-3,3); a=5*s-s*x+c*y/2; b=-5*s+c*x/2-s*y
            Q.append((max(a,Fr(1,50))+R(0,.01),min(b,-Fr(1,50))+R(0,.01)*-1,(s*x*x-c*x*y+s*y*y)/2))
    # hubs tangent to concave decreasing curve w=-(e^u) like : slope -1/t
    sc=R(1,30); 
    for _ in range(nx):
        u=R(-3,3); t=R(1,10)**rng.choice([1,-1])
        # tangent line at point parametrised so that envelope concave: h = sup-type function of t
        X.append((t, t*0 + (sc*2*Fr(int(1000*float(t)**.5),1000)) + R(-.02,.02)-rng.choice([0,0,5])))
    X=[(t,-abs(h) if rng.random()<.5 else h) for t,h in X] if rng.random()<.3 else X
    return P,Q,X
if __name__=='__main__':
    seed=int(sys.argv[1]); T=float(sys.argv[2]); wrong=len(sys.argv)>3
    rng=random.Random(seed); st=dict(conf=0,arc=0,pairs=0,maxruns=0,maxhub=0,L1=0,L1fail=0,L2max=0,L2fail=0,tie=0,maxcr=0)
    t0=time.time()
    while time.time()-t0<T:
        n=rng.choice([(2,2,5),(3,3,8),(5,5,12),(8,8,16),(12,12,20)])
        P,Q,X=rnd(rng,rng.randint(0,1),*n)
        try: S,cr=check(P,Q,X,st,wrong); st['maxcr']=max(st['maxcr'],len(cr))
        except Tie: st['tie']+=1
    print(st)
