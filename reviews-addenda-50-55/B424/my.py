import sys,random,itertools
from fractions import Fraction as Fr
from collections import Counter
def d3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def ori(a,b,c,d): return d3(sub(b,a),sub(c,a),sub(d,a))
def d4(r): return sum((-1)**i*r[0][i]*d3(*[[x[j] for j in range(4) if j!=i] for x in r[1:]]) for i in range(4))
def par(t):
    s=tuple(sorted(t)); return s,(-1)**sum(t[i]>t[j] for i in range(len(t)) for j in range(i+1,len(t)))
def bd(ch):
    out=Counter()
    for t,c in ch.items():
        for i in range(len(t)):
            out[t[:i]+t[i+1:]]+=(-1)**i*c
    return {k:v for k,v in out.items() if v}
def add(ch,t,c):
    s,e=par(t); ch[s]=ch.get(s,0)+c*e
    if ch[s]==0: del ch[s]
def free(m): return [(j,k) for j in range(2,m-1) for k in range(2,m-1) if (j-k)%3==2]
def coords(m,M):
    q=4*(M+m); P={}
    for j in range(1,m+1):
        P['B',j]=(1,-(M+j),0,Fr(q)**(2*j-1)); P['C',j]=(1,M+j,Fr(q)**(2*j),0)
    for i in range(-3*m,3*m+1):P['A',i]=(0,0,1,Fr(q)**(2*i))
    return P,(1,0,Fr(q)**2,Fr(q)),q
def build(m,up,M=1):
    """T,G as oriented chains, all signs decided by determinants in R^4, not by the lemmas"""
    P,p,q=coords(m,M); S={}
    for j in range(1,m):
        for k in range(1,m):
            e=j-k
            if e%3==2:
                i= e+1 if (j==1 or (j,k) in up) else e-2
            else: i=3*(e//3)
            S.setdefault(i,[]).append((j,k))
    J={};T={};NN={}
    for i,cs in S.items():
        ch={}
        for j,k in cs:
            t=(('B',j),('B',j+1),('C',k),('C',k+1)); assert d4([P[x] for x in t])>0
            add(ch,t,1)
        b=bd(ch); n=0
        for t,c in b.items():
            assert abs(c)==1
            s=d4([P['A',i]]+[P[x] for x in t])*c; assert s!=0
            if s>0: add(T,(('A',i),)+t,c)
            else:
                n+=1; assert ('C',m) in t or ('B',m) in t
        NN[i]=n
    for t,c in T.items(): assert abs(c)==1 and d4([P[x] for x in t])*c>0
    G=bd(T)
    for t,c in G.items(): assert abs(c)==1 and d4([p]+[P[x] for x in t])*c>0
    return T,G,NN
def chart(m,M,eps):
    P,p,q=coords(m,M)
    X={}
    for k,v in P.items():
        if k[0]=='A': v=(eps,)+v[1:]
        X[k]=tuple(Fr(x)/v[0] for x in v[1:])
    return X,tuple(Fr(x) for x in p[1:])
def signs_ok(T,G,X,p):
    return all(-0+ori(*[X[x] for x in t])*c>0 for t,c in T.items()) and all(ori(p,*[X[x] for x in t])*c>0 for t,c in G.items())
def polytri(pts):  # ear clipping, exact, straight corners allowed; pts list (id,(x,y)) ccw
    def a(u,v,w): return (v[0]-u[0])*(w[1]-u[1])-(v[1]-u[1])*(w[0]-u[0])
    pts=list(pts);out=[]
    while len(pts)>3:
        n=len(pts)
        for i in range(n):
            u,v,w=pts[i-1],pts[i],pts[(i+1)%n]
            if a(u[1],v[1],w[1])<=0: continue
            if any(a(u[1],v[1],y[1])>=0 and a(v[1],w[1],y[1])>=0 and a(w[1],u[1],y[1])>=0 for y in pts if y not in(u,v,w)): continue
            out.append((u[0],v[0],w[0])); pts.pop(i); break
        else: raise Exception('no ear')
    assert a(*[y[1] for y in pts])>0
    out.append(tuple(y[0] for y in pts)); return out
def fill(G,X0,p,seed=0):
    rnd=random.Random(seed)
    names=sorted({x for t in G for x in t}); g=len(names)
    X0={u:sub(X0[u],p) for u in names}
    while 1:
        L=[[rnd.randint(-9,9) for _ in range(3)] for _ in range(3)]
        if d3(*L)<=0: continue
        X={u:tuple(sum(a*b for a,b in zip(r,X0[u])) for r in L) for u in names}
        ed={tuple(sorted(e)) for t in G for e in itertools.combinations(t,2)}
        if any(c==0 for v in X.values() for c in v): continue
        bad=False
        for u,v in ed:
            a,b=X[u],X[v]
            for i in range(3):  # plane x_i=0: crossing point with another coord 0?
                if a[i]*b[i]<0:
                    t=a[i]/(a[i]-b[i]); x=[a[h]+t*(b[h]-a[h]) for h in range(3)]
                    if sum(c==0 for c in x)!=1: bad=True
        if not bad: break
    Z=[];cnt=[0]
    def new(x): cnt[0]+=1; n=('z',cnt[0]); X[n]=tuple(x); return n
    dbl={u:new([2*c for c in X[u]]) for u in names}
    cut={}
    def ecut(u,v):
        u,v=min(u,v),max(u,v)
        if (u,v) not in cut:
            a,b=X[dbl[u]],X[dbl[v]]; l=[]
            for i in range(3):
                if a[i]*b[i]<0:
                    t=a[i]/(a[i]-b[i]); l.append((t,tuple(a[h]+t*(b[h]-a[h]) if h!=i else Fr(0) for h in range(3))))
            l.sort(); assert len({t for t,_ in l})==len(l)
            cut[u,v]=[dbl[u]]+[new(x) for _,x in l]+[dbl[v]]
        return cut[u,v]
    S=set();axis=set()
    for t,c in G.items():
        if c<0:t=(t[1],t[0],t[2])
        assert d3(*[X[x] for x in t])>0
        # flat pieces: clip polygon octant by octant
        cyc=[]
        for a,b in ((0,1),(1,2),(2,0)):
            l=ecut(t[a],t[b]); l=l if t[a]<t[b] else l[::-1]; cyc+=l[:-1]
        loc={X[x]:x for x in cyc}
        polys=[[X[x] for x in cyc]]
        for i in range(3):
            np=[]
            for Q in polys:
                for s in (1,-1):
                    r=[]
                    for a,b in zip(Q,Q[1:]+Q[:1]):
                        if a[i]*s>=0: r.append(a)
                        if a[i]*b[i]<0:
                            tt=a[i]/(a[i]-b[i]); r.append(tuple(a[h]+tt*(b[h]-a[h]) if h!=i else Fr(0) for h in range(3)))
                    if any(x[i]*s>0 for x in r): np.append(r)
            polys=np
        z=new([sum(X[u][h] for u in t)/2 for h in range(3)]); shell=[t[::-1]]
        for Q in polys:
            ids=[]
            for x in Q:
                if x not in loc:
                    assert sum(c==0 for c in x)==2; loc[x]=new(x); axis.add(loc[x])
                ids.append(loc[x])
            sg=[1 if sum(x[h] for x in Q)>0 else -1 for h in range(3)]
            assert all(x[h]*sg[h]>=0 for x in Q for h in range(3))
            # fan: strictly convex polygon
            for a in range(1,len(ids)-1):
                tr=(ids[0],ids[a],ids[a+1]); assert d3(*[X[x] for x in tr])>0
                S.add(tr); shell.append(tr)
        for a,b in ((0,1),(1,2),(2,0)):
            u,v=t[a],t[b]; f=1
            if u>v: u,v,f=v,u,-1
            l=ecut(u,v); q=[(u,v,l[-1])]+[(u,l[h+1],l[h]) for h in range(len(l)-1)]
            shell+= [x if f==1 else x[::-1] for x in q]
        for tr in shell: Z.append((z,)+tr)
    assert len(axis)==6
    N=len({x for t in S for x in t}); assert N<=10*g-12
    n1=cnt[0]; assert n1<=12*g-16
    stats=Counter(); mk=0
    def raise_(u,lam):
        w=new([lam*c for c in X[u]])
        for t in [t for t in S if u in t]:
            S.remove(t); i=t.index(u); x,y=t[(i+1)%3],t[(i+2)%3]
            Z.append((u,x,y,w)); S.add((w,x,y))
        if u in axis: axis.remove(u); axis.add(w)
        return w
    while 1:
        deg=Counter(x for t in S for x in t)
        assert all(deg[a]>=4 for a in axis)
        r=[x for x in deg if x not in axis]
        if not r: break
        v=min(r,key=lambda x:(deg[x],x)); k=deg[v]; assert k<=6; mk=max(mk,k)
        nx={}
        for t in S:
            if v in t: i=t.index(v); nx[t[(i+1)%3]]=t[(i+2)%3]
        cyc=[min(nx)]
        while nx[cyc[-1]]!=cyc[0]: cyc.append(nx[cyc[-1]])
        assert len(cyc)==k
        zc=[h for h in range(3) if X[v][h]==0]; assert len(zc)<=1
        if zc:
            on=[i for i,u in enumerate(cyc) if X[u][zc[0]]==0]; assert len(on)==2
            i,j=on; parts=[cyc[i:j+1],cyc[j:]+cyc[:i+1]]; stats['plane']+=1
        else: parts=[cyc]; stats['open']+=1
        D=[]
        for pt in parts:
            sg=[1 if sum((X[u][h]>0)-(X[u][h]<0) for u in pt)>0 else -1 for h in range(3)]
            assert all(X[u][h]*sg[h]>=0 for u in pt for h in range(3))
            f=sg[0]*sg[1]*sg[2]
            pr=[]
            for u in pt:
                x=[X[u][h]*sg[h] for h in range(3)]; s=sum(x); pr.append((u,(x[0]/s,x[1]/s)))
            if f<0: pr=pr[::-1]
            for tr in polytri(pr): D.append(tr if f>0 else tr[::-1])
        mx=0
        for d in D:
            x,y,z=[X[u] for u in d]; dt=d3(x,y,z); assert dt>0
            mx=max(mx,(d3(X[v],y,z)+d3(x,X[v],z)+d3(x,y,X[v]))/dt)
        if mx>=1:
            lam=mx.__floor__()+1; ren={u:raise_(u,lam) for u in cyc}
            D=[tuple(ren[u] for u in d) for d in D]; stats['raised']+=1
        else: stats['noraise']+=1
        for t in [t for t in S if v in t]: S.remove(t)
        for d in D: S.add(d); Z.append((v,)+d)
    assert len(S)==8 and cnt[0]<=72*g-124
    return X,Z,S,cnt[0],g,L,stats
def check(T,X,Z,S):
    ch={};vol=0
    for t,c in T.items(): add(ch,t,c)
    nt=len(ch)
    for t in Z:
        s,_=par(t); assert s not in ch
        add(ch,t,1)
    for t,c in ch.items():
        o=ori(*[X[x] for x in t])*c; assert abs(c)==1 and o>0; vol+=o
    F={}
    for t,c in ch.items():
        for i in range(4): F.setdefault(t[:i]+t[i+1:],[]).append((-1)**i*c)
    B={}
    for f,l in F.items():
        if len(l)==1:B[f]=l[0]
        else: assert sorted(l)==[-1,1]
    O={par(t)[0]:par(t)[1] for t in S}; assert B==O
    # convexity of octahedron: all points weakly inside every facet
    used={x for t in ch for x in t}; assert len({X[x] for x in used})==len(used)
    hv={x for t in S for x in t}
    for t in S:
        for x in used:
            o=ori(*[X[y] for y in t],X[x]); assert o<0 if x not in t else o==0
    assert vol==sum(d3(*[X[x] for x in t]) for t in S)
    return frozenset(ch),used
def proper(P,Q,X):  # exact circuit test: conv P & conv Q = conv(P & Q)
    U=sorted(set(P)|set(Q))
    for f in itertools.combinations(U,5):
        c=[(-1)**i*ori(*[X[x] for x in f[:i]+f[i+1:]]) for i in range(5)]
        for s in (1,-1):
            if any(c) and all((x in P) if y*s>0 else (x in Q) if y*s<0 else True for x,y in zip(f,c)): return False
    return True
