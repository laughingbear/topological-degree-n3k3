# own program of reader B354: walk along G, exact. p,q=(g1,g2,c); hub=(t,h)
from fractions import Fraction as Fr
from collections import defaultdict
class Degenerate(Exception): pass
def start(P,Q,X,y):
    best=None
    for ix,(t,h) in enumerate(X):
        # F_x(v1)=min f + t min g - h : root = max of roots
        m=None
        for i,p in enumerate(P):
            for j,q in enumerate(Q):
                r=(h-(p[1]*y+p[2])-t*(q[1]*y+q[2]))/(p[0]+t*q[0])
                if m is None or r>m[0]: m=(r,i,j,ix)
                elif r==m[0]: raise Degenerate
        if best is None or m[0]<best[0]: best=m
        elif m[0]==best[0]: raise Degenerate
    return best
def walk(P,Q,X,y0,sgn):
    """events from height y0 in direction sgn: list of (height,type,old,new), states"""
    v1,i,j,x=start(P,Q,X,y0); y=y0; st=[(i,j,x)]; ev=[]
    while True:
        p,q=P[i],Q[j]; t,h=X[x]
        A=p[0]+t*q[0];B=p[1]+t*q[1];C=h-p[2]-t*q[2]
        m=-B/A;c=C/A
        fm=p[0]*m+p[1]; fc=p[0]*c+p[2]; gm=q[0]*m+q[1]; gc=q[0]*c+q[2]
        if not(fm>0 and gm<0): raise AssertionError('Lemma M+ fails')
        cand=None
        def tr(al,be,typ,k):   # al*Y+be is <=0 now, looks for zero ahead
            nonlocal cand
            if al*sgn<=0: return
            Y=-be/al
            if (Y-y)*sgn<=0:
                if (Y-y)*sgn<0: raise AssertionError('state not valid')
                raise Degenerate
            if cand is None or (Y-cand[0])*sgn<0: cand=(Y,typ,k)
            elif Y==cand[0]: raise Degenerate
        for k,r in enumerate(P):
            if k!=i: tr(fm-r[0]*m-r[1],fc-r[0]*c-r[2],'a',k)
        for k,r in enumerate(Q):
            if k!=j: tr(gm-r[0]*m-r[1],gc-r[0]*c-r[2],'b',k)
        for k,(t2,h2) in enumerate(X):
            if k!=x: tr(fm+t2*gm,fc+t2*gc-h2,'x',k)
        if cand is None: return ev,st
        Y,typ,k=cand
        old={'a':i,'b':j,'x':x}[typ]
        ev.append((Y,typ,old,k,m*Y+c)); y=Y
        if typ=='a': i=k
        elif typ=='b': j=k
        else: x=k
        st.append((i,j,x))
def full(P,Q,X,y0=Fr(1,97)):
    u,su=walk(P,Q,X,y0,1); d,sd=walk(P,Q,X,y0,-1)
    ev=[(Y,t,n,o,v) for (Y,t,o,n,v) in reversed(d)]+u
    st=list(reversed(sd))+su[1:]
    return ev,st
def ev_aff(r,v1,v2): return r[0]*v1+r[1]*v2+r[2]
def runs(ev):
    F=defaultdict(list);G=defaultdict(list)
    for n,e in enumerate(ev):
        if e[1]=='a':F[frozenset(e[2:4])].append(n)
        if e[1]=='b':G[frozenset(e[2:4])].append(n)
    best=(0,None,None); 
    for a,la in F.items():
        for b,lb in G.items():
            w=sorted([(n,0) for n in la]+[(n,1) for n in lb]); r=1+sum(w[i][1]!=w[i+1][1] for i in range(len(w)-1))
            if r>best[0]: best=(r,a,b,''.join('ab'[z[1]] for z in w))
    return best,F,G
def check(P,Q,X,ev,st):
    """all checks of the chain on one configuration; returns statistics"""
    s=defaultdict(int)
    f=lambda a,b:min(ev_aff(r,a,b) for r in P); g=lambda a,b:min(ev_aff(r,a,b) for r in Q)
    pi=lambda u:min((h-u)/t for t,h in X)
    # hub arcs: one each
    hubs=[x for n,(i,j,x) in enumerate(st) if n==0 or st[n-1][2]!=x]
    assert len(hubs)==len(set(hubs))
    # sample points on G : events and midpoints between them
    pts=[(e[4],e[0]) for e in ev]
    for z,w in zip(pts,pts[1:]):
        assert f(*z)<f(*w) and g(*z)>g(*w)
    for z in pts: assert g(*z)==pi(f(*z))
    # events on arc of hub: convex => each line at most twice per hub
    best,F,G=runs(ev)
    assert best[0]<=10
    assert len(F)<=3*len(P) and len(G)<=3*len(Q)
    hubat=[st[n][2] for n in range(len(ev))]
    for D in (F,G):
        for k,l in D.items():
            c=defaultdict(int)
            for n in l: c[hubat[n]]+=1
            assert max(c.values())<=2
    # points with g=q : for each q, all events with q attained, plus the midpoint of each interval
    def lemma(P,Q,F,ev,st,f,g,pi,attain_g):
        for W,l in F.items():
            i,k=tuple(W); p,ps=P[i],P[k]
            if len(l)<2: continue
            for jq,q in enumerate(Q):
                a1,a2=pts2[l[0]],pts2[l[-1]]
                # L(u)=q(z), p(z)=u, z on W : by the two points
                pa,pb=ev_aff(p,*a1),ev_aff(p,*a2); assert pa!=pb
                qa,qb=ev_aff(q,*a1),ev_aff(q,*a2)
                L=lambda u:qa+(qb-qa)*(u-pa)/(pb-pa)
                for n in l:
                    u=f(*pts2[n]); assert pi(u)<=L(u); s['B']+=1
                for n in range(l[0]+1,l[-1]):
                    if attain_g[n][jq]:
                        b=pts2[n]; d=p[0]-ps[0]
                        w1=-((p[1]-ps[1])*b[1]+p[2]-ps[2])/d
                        if b[0]>w1:
                            u=f(*b); assert pi(u)>L(u),'Lemma 1A FAILS'; s['A']+=1
    pts2=pts
    att=[[g(*z)==ev_aff(q,*z) for q in Q] for z in pts]
    lemma(P,Q,F,ev,st,f,g,pi,att)
    # reversal, written out: (v1,v2)->(v1,-v2), f<->g, pi->inverse, order reversed
    P2=[(q[0],-q[1],q[2]) for q in Q];Q2=[(p[0],-p[1],p[2]) for p in P];X2=[(1/t,h/t) for t,h in X]
    N=len(ev); pts2=[(z[0],-z[1]) for z in reversed(pts)]
    F2={k:sorted(N-1-n for n in l) for k,l in G.items()}
    f2=lambda a,b:min(ev_aff(r,a,b) for r in P2); g2=lambda a,b:min(ev_aff(r,a,b) for r in Q2)
    pi2=lambda u:min((h-u)/t for t,h in X2)
    att2=[[g2(*z)==ev_aff(q,*z) for q in Q2] for z in pts2]
    lemma(P2,Q2,F2,None,None,f2,g2,pi2,att2)
    s['runs']=best[0]; s['word']=best[3] if best[1] else ''; s['members']=len(set(st)); s['cells']=len(st)
    return s
def family(st):
    """greedy (in order and few-conflicts-first) family; lower bound for the largest"""
    M=list(dict.fromkeys(st)); c=defaultdict(int)
    key=lambda m:((m[0],m[1],'pq'),(m[0],m[2],'px'),(m[1],m[2],'qx'))
    for m in M:
        for k in key(m): c[k]+=1
    b=0
    for o in (M,sorted(M,key=lambda m:sum(c[k] for k in key(m)))):
        u=set();n=0
        for m in o:
            if not any(k in u for k in key(m)): u.update(key(m)); n+=1
        b=max(b,n)
    return b
