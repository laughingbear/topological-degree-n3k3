# B355 own exact program: trace G from below, words of wall crossings, Lemma 1 (A),(B), counts
from fractions import Fraction as Fr
import random, itertools, sys
from collections import defaultdict
class Degenerate(Exception): pass
def ev(p,v): return p[0]*v[0]+p[1]*v[1]+p[2]
def amin(P,v):
    vals=[ev(p,v) for p in P]; m=min(vals); return m,vals.index(m),vals.count(m)
def start(P,Q,X,y):
    best=None
    for k,(t,h) in enumerate(X):
        v1=Fr(-10**9)
        while True:   # Newton on concave increasing function, from the left converges after 1st step from right side
            f,i,_=amin(P,(v1,y)); g,j,_=amin(Q,(v1,y)); F=f+t*g-h
            if F==0: break
            v1=v1-F/(P[i][0]+t*Q[j][0])
        if best is None or v1<best[0]: best=(v1,k)
    return best
def trace(P,Q,X):
    lines=[]
    y=Fr(-10**7)
    v1,x=start(P,Q,X,y); v=(v1,y)
    _,i,c=amin(P,v); _,j,c2=amin(Q,v)
    if c>1 or c2>1: raise Degenerate
    cells=[(i,j,x)]; events=[]
    while True:
        t,h=X[x]; G=(P[i][0]+t*Q[j][0],P[i][1]+t*Q[j][1]); d=(-G[1]/G[0],Fr(1))
        cand=[]
        for S,cur,l in ((P,i,'f'),(Q,j,'g')):
            c=S[cur]
            for m,s in enumerate(S):
                if m==cur: continue
                r=(s[0]-c[0])*d[0]+(s[1]-c[1])*d[1]
                if r<0: cand.append(((ev(s,v)-ev(c,v))/-r,l,m))
        fv,gv=ev(P[i],v),ev(Q[j],v); fd=P[i][0]*d[0]+P[i][1]; gd=Q[j][0]*d[0]+Q[j][1]
        assert fd>0 and gd<0       # Lemma M+
        for m,(tt,hh) in enumerate(X):
            if m==x: continue
            r=fd+tt*gd
            if r>0: cand.append(((hh-fv-tt*gv)/r,'x',m))
        if not cand: break
        cand.sort()
        if len(cand)>1 and cand[0][0]==cand[1][0]: raise Degenerate
        tau,l,m=cand[0]
        if tau<=0: raise Degenerate
        v=(v[0]+tau*d[0],v[1]+tau)
        if l=='f': events.append(('f',i,m,x,v)); i=m
        elif l=='g': events.append(('g',j,m,x,v)); j=m
        else: events.append(('x',x,m,None,v)); x=m
        cells.append((i,j,x))
    return cells,events
def runs(w):
    return sum(1 for a,b in zip(w,w[1:]) if a!=b)+(1 if w else 0)
def analyse(P,Q,X,lemma=True):
    cells,events=trace(P,Q,X)
    # every hub one arc
    hs=[c[2] for c in cells]; seq=[h for h,_ in itertools.groupby(hs)]; assert len(seq)==len(set(seq))
    pos=defaultdict(list)
    for n,(l,a,b,x,v) in enumerate(events):
        if l!='x': pos[(l,min(a,b),max(a,b))].append((n,v,x))
    fw=[k for k in pos if k[0]=='f']; gw=[k for k in pos if k[0]=='g']
    # line met at most twice in one hub
    for k in pos:
        c=defaultdict(int)
        for n,v,x in pos[k]: c[x]+=1
        assert max(c.values())<=2
    best=0; arg=None; rmax=0; chk=0
    for W in fw:
        for V in gw:
            w=sorted([(n,'a',x) for n,_,x in pos[W]]+[(n,'b',x) for n,_,x in pos[V]])
            r=runs([z[1] for z in w])
            hub=defaultdict(str)
            for n,c,x in w: hub[x]+=c
            rmax=max(rmax,sum('ab' in s for s in hub.values()))
            if r>best: best=r;arg=(W,V,''.join(z[1] for z in w))
    if lemma:
        for l,S,T in (('f',P,Q),('g',Q,P)):
            for W in (fw if l=='f' else gw):
                p,ps=S[W[1]],S[W[2]]; A=pos[W]
                if len(A)<2: continue
                n0,n1=A[0][0],A[-1][0]
                for (ll,a,b,x,v) in events[n0+1:n1]:
                    if ll=='x' or ll==l: continue
                    q=T[a]
                    D=(p[0]-ps[0],p[1]-ps[1],p[2]-ps[2])
                    if D[0]==0: continue
                    c1=-(D[1]*v[1]+D[2])/D[0]
                    if v[0]<=c1: continue
                    u=min(ev(s,v) for s in S)
                    # z on W with p(z)=u
                    det=D[0]*p[1]-D[1]*p[0]; r1=-D[2]; r2=u-p[2]
                    z=((r1*p[1]-D[1]*r2)/det,(D[0]*r2-r1*p[0])/det)
                    assert ev(z and p,z)==u and ev(D,z)==0
                    for q in (T[a],T[b]):
                        assert ev(q,z)<ev(q,v),"LEMMA 1A FAILS"
                        chk+=1
    return dict(cells=cells,events=events,best=best,arg=arg,rmax=rmax,chk=chk,fw=len(fw),gw=len(gw))
def famcount(cells):
    sp,sq,sx=set(),set(),set(); n=0
    for p,q,x in set(cells):
        if (p,q) in sp or (p,x) in sq or (q,x) in sx: continue
        sp.add((p,q)); sq.add((p,x)); sx.add((q,x)); n+=1
    return n
def rnd(rng,nP,nQ,nX,mode):
    R=lambda a,b: Fr(rng.randint(a*997,b*997)+rng.randint(1,96)/Fr(97),997)
    if mode==0:
        P=[(R(1,30),R(1,30),R(-40,40)) for _ in range(nP)]; Q=[(R(1,30),-R(1,30),R(-40,40)) for _ in range(nQ)]
        X=[(R(1,20)/R(1,20),R(-40,40)) for _ in range(nX)]
        return P,Q,X
    # pieces tangent to concave surfaces, hubs tangent to concave chain
    def tang(sg):
        a=[]
        for _ in range(n):
            g1=R(1,30); g2=R(1,30); a.append((g1,sg*g2,(g1*g1+g2*g2)/R(8,12) if mode==1 else (g1-15)**2/10+(g2-15)**2/10+R(0,1)/5))
        return a
    n=nP;P=tang(1); n=nQ;Q=tang(-1)
    X=[]
    for _ in range(nX):
        t=R(1,30)/R(5,15); X.append((t,-(t-R(0,3))**2*R(0,4) if mode==1 else R(-3,3)+20*t.limit_denominator(1000)/(1+t)))
    return P,Q,X
if __name__=='__main__':
    rng=random.Random(355); tot=defaultdict(int); top=0;chk=0;rm=0;deg=0;worst=0
    N=int(sys.argv[1])
    for it in range(N):
        a,b,c=rng.randint(3,20),rng.randint(3,20),rng.randint(3,30)
        P,Q,X=rnd(rng,a,b,c,it%3)
        try: r=analyse(P,Q,X)
        except Degenerate: deg+=1; continue
        tot[r['best']]+=1; chk+=r['chk']; rm=max(rm,r['rmax'])
        assert r['best']<=10
        m=famcount(r['cells']); worst=max(worst,m/(a*b*c)**.5); assert m<=2*c+27*(a*b*c)**.5
    print('degenerate',deg,'runs histogram',dict(sorted(tot.items())),'1A checks',chk,'max r',rm,'max family/sqrt(PQX)',round(worst,3))
