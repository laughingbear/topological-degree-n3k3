# One point set in 3-space with 2^(c n^2) triangulations: exact check.
# Step 1: the stripes of section 3 (three free places) as a set of tetrahedra T in ordinary 3-space, border G.
# Step 2: fill the space between G and an octahedron with O(m) extra points. All numbers are fractions.
import sys, random, itertools
from fractions import Fraction as Fr
from collections import defaultdict
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(l,a): return tuple(l*x for x in a)
def orient(a,b,c,d): return det3(sub(b,a),sub(c,a),sub(d,a))
def build(m,choice,eps,M=1):
    q=4*(M+m); pos={}
    for j in range(1,m+1):
        pos[('B',j)]=(Fr(-(M+j)),Fr(0),Fr(q)**(2*j-1))
        pos[('C',j)]=(Fr(M+j),Fr(q)**(2*j),Fr(0))
    cells=[(j,k) for j in range(1,m) for k in range(1,m)]
    st=defaultdict(list); free=[]
    for j,k in cells:
        e=j-k; i=3*(e//3)
        if e%3==2:
            if j==1: i=e+1
            elif 2<=j<=m-2 and 2<=k<=m-2:
                free.append((j,k)); i=e+1 if choice(j,k) else e-2
            else: i=e-2
        st[i].append((j,k))
    p=(Fr(0),Fr(q)**2,Fr(q))
    T=[]
    for i,cs in st.items():
        pos[('A',i)]=(Fr(0),1/eps,Fr(q)**(2*i)/eps)
        cnt={}
        for j,k in cs:
            t=[('B',j),('B',j+1),('C',k),('C',k+1)]
            for f in itertools.combinations(t,3):
                f=frozenset(f); o=[x for x in t if x not in f][0]
                if f in cnt: del cnt[f]
                else: cnt[f]=o
        for f,o in cnt.items():
            a,b,c=sorted(f)
            s1=orient(pos[a],pos[b],pos[c],pos[o]); s2=orient(pos[a],pos[b],pos[c],pos[('A',i)])
            assert s1!=0 and s2!=0
            if (s1>0)==(s2>0): T.append(f|{('A',i)})
    return pos,T,p,free
def border(tets):
    cnt=defaultdict(int)
    for t in tets:
        for v in t: cnt[t-{v}]+=1
    assert max(cnt.values())<=2
    return {f for f,c in cnt.items() if c==1}
def planar_triang(P,xy):
    # triangulate a simple polygon (counterclockwise), straight corners allowed, exact
    def o(a,b,c): return (xy[b][0]-xy[a][0])*(xy[c][1]-xy[a][1])-(xy[b][1]-xy[a][1])*(xy[c][0]-xy[a][0])
    n=len(P)
    if n==3:
        assert o(*P)>0; return [tuple(P)]
    # leftmost-lowest corner is strictly convex
    i=min(range(n),key=lambda i:(xy[P[i]][0],xy[P[i]][1]))
    Q=P[i:]+P[:i]; v,w,u=Q[0],Q[1],Q[-1]
    assert o(u,v,w)>0
    ins=[x for x in Q[2:-1] if o(u,v,x)>=0 and o(v,w,x)>=0 and o(w,u,x)>=0]
    # points on the segment uw count as inside
    if not ins:
        return [(u,v,w)]+planar_triang(Q[1:],xy)
    x=max(ins,key=lambda x:(o(w,u,x)*-1, -((xy[x][0]-xy[v][0])**2+(xy[x][1]-xy[v][1])**2)))
    # farthest from line uw towards v = smallest... o(w,u,x) is largest near v
    x=max(ins,key=lambda x:(o(w,u,x), -((xy[x][0]-xy[v][0])**2+(xy[x][1]-xy[v][1])**2)))
    k=Q.index(x)
    return planar_triang(Q[:k+1],xy)+planar_triang([v]+Q[k:],xy)
def close(pos,G,p,seed=1,log=print):
    # returns extra positions and tetrahedra; works in coordinates with p = 0 and three general axes
    rnd=random.Random(seed)
    # scale directions first so that the axes are not swallowed by the huge numbers
    vs=sorted({v for f in G for v in f})
    while True:
        Ax=[tuple(Fr(rnd.randint(-50,50)) for _ in range(3)) for _ in range(3)]
        if det3(*Ax)!=0: break
    def lin(x):
        y=sub(x,p); return tuple(sum(r[i]*y[i] for i in range(3)) for r in Ax)
    X={v:lin(pos[v]) for v in vs}
    assert all(all(c!=0 for c in X[v]) for v in vs)
    # orient G as seen from 0
    tri=[]
    for f in G:
        a,b,c=sorted(f); d=det3(X[a],X[b],X[c]); assert d!=0
        tri.append((a,b,c) if d>0 else (a,c,b))
    tets=[]; N=[0]
    def new(x):
        N[0]+=1; k=('S',N[0]); X[k]=x; return k
    two={v:new(mul(Fr(2),X[v])) for v in vs}
    # crossing points on the edges of 2G
    onedge={}
    for a,b,c in tri:
        for u,v in ((a,b),(b,c),(c,a)):
            key=(min(u,v),max(u,v))
            if key in onedge: continue
            P0,P1=X[two[key[0]]],X[two[key[1]]]; L=[]
            for i in range(3):
                if (P0[i]>0)!=(P1[i]>0):
                    s=P0[i]/(P0[i]-P1[i]); L.append((s,i))
            L.sort(); assert len({s for s,_ in L})==len(L)
            pts=[]
            for s,i in L:
                x=[P0[j]+s*(P1[j]-P0[j]) for j in range(3)]; x[i]=Fr(0); pts.append(new(tuple(x)))
            onedge[key]=pts
    surf=[]; axis=0
    for a,b,c in tri:
        ring=[]
        for u,v in ((a,b),(b,c),(c,a)):
            key=(min(u,v),max(u,v)); pts=onedge[key] if key[0]==u else onedge[key][::-1]
            ring+= [two[u]]+pts
        # cut the flat triangle by the three coordinate planes
        polys=[ring]; inner={}
        for i in range(3):
            out=[]
            for P in polys:
                pp=[];nn=[];n=len(P)
                for t in range(n):
                    u,v=P[t],P[(t+1)%n]; xu,xv=X[u][i],X[v][i]
                    if xu>=0: pp.append(u)
                    if xu<=0: nn.append(u)
                    if (xu>0 and xv<0) or (xu<0 and xv>0):
                        key=(min(u,v),max(u,v),i)
                        if key not in inner:
                            s=xu/(xu-xv); x=[X[u][j]+s*(X[v][j]-X[u][j]) for j in range(3)]; x[i]=Fr(0)
                            for j in range(3):
                                if X[u][j]==0 and X[v][j]==0: x[j]=Fr(0)
                            inner[key]=new(tuple(x)); axis+=1
                        pp.append(inner[key]); nn.append(inner[key])
                for R in (pp,nn):
                    if len(R)>=3 and any(X[u][i]!=0 for u in R): out.append(R)
            polys=out
        pieces=[]
        for P in polys:
            sg=[next((1 if X[u][i]>0 else -1) for u in P if X[u][i]!=0) for i in range(3)]
            xy=flat(P,X,sg); pieces+=planar_triang(P,xy)
        surf+=pieces
        z=new(tuple((X[a][i]+X[b][i]+X[c][i])/2 for i in range(3)))   # inside the prism between t and 2t
        tets.append(frozenset((z,a,b,c)))
        for t in pieces: tets.append(frozenset((z,)+t))
        for u,v in ((a,b),(b,c),(c,a)):
            l,h=min(u,v),max(u,v); L=[two[l]]+onedge[(l,h)]+[two[h]]
            for s,t in zip(L,L[1:]): tets.append(frozenset((z,l,s,t)))
            tets.append(frozenset((z,l,h,two[h])))
    # now remove corners one by one until the 6 axis points are left
    tr=set(surf); at=defaultdict(set)
    for t in tr:
        for v in t: at[v].add(t)
    n0=len(at)
    def isaxis(v): return sum(1 for c in X[v] if c==0)==2
    raised=0; maxdeg=0
    while True:
        cand=[v for v in at if not isaxis(v)]
        if not cand: break
        v=min(cand,key=lambda v:(len(at[v]),v)); maxdeg=max(maxdeg,len(at[v]))
        nxt={}
        for t in at[v]:
            i=t.index(v); nxt[t[(i+1)%3]]=t[(i+2)%3]
        s=min(nxt); ring=[s]
        while nxt[ring[-1]]!=s: ring.append(nxt[ring[-1]])
        assert len(ring)==len(nxt)
        zero=[i for i in range(3) if X[v][i]==0]
        parts=[ring]
        if zero:
            i=zero[0]; on=[u for u in ring if X[u][i]==0]; assert len(on)==2
            r=ring.index(on[0]); R=ring[r:]+ring[:r]; e=R.index(on[1]); parts=[R[:e+1],R[e:]+[R[0]]]
        new_t=[]
        for P in parts:
            sg=[next((1 if X[u][i]>0 else -1) for u in P+[v] if X[u][i]!=0) for i in range(3)]
            assert all(X[u][i]*sg[i]>=0 for u in P for i in range(3))
            new_t+=planar_triang(P,flat(P,X,sg))
        lam=Fr(0)
        for a,b,c in new_t:
            D=det3(X[a],X[b],X[c]); assert D>0
            lam=max(lam,(det3(X[v],X[b],X[c])+det3(X[a],X[v],X[c])+det3(X[a],X[b],X[v]))/D)
        if lam>=1:
            l=Fr(2)
            while l<=lam: l*=2
            ren={}
            for u in ring:
                w=new(mul(l,X[u])); raised+=1; ren[u]=w
                for t in list(at[u]):
                    tets.append(frozenset((w,)+t))
                    t2=tuple(w if x==u else x for x in t)
                    for x in t: at[x].discard(t)
                    for x in t2: at[x].add(t2)
                del at[u]
            new_t=[tuple(ren[x] for x in t) for t in new_t]
        for t in list(at[v]):
            for x in t: at[x].discard(t)
        del at[v]
        for t in new_t:
            tets.append(frozenset(t)|{v})
            for x in t: at[x].add(t)
    assert len(at)==6
    top={t for v in at for t in at[v]}; assert len(top)==8
    log('extra points',N[0],'corners of the cut 2G',n0,'raised',raised,'largest degree removed',maxdeg,'axis points',axis)
    return X,tets,{frozenset(t) for t in top},lin
def flat(P,X,sg):
    # central projection of a closed octant to a plane, orientation as seen from outside
    out={}
    for u in P:
        y=[X[u][i]*sg[i] for i in range(3)]; s=sum(y); assert s>0
        a,b=y[0]/s,y[1]/s
        out[u]=(a,b) if sg[0]*sg[1]*sg[2]>0 else (b,a)
    return out
def check(X,tets,top):
    assert len(set(tets))==len(tets)
    cnt=defaultdict(list); vol=Fr(0)
    for t in tets:
        L=sorted(t); d=orient(*[X[v] for v in L]); assert d!=0; vol+=abs(d)
        for v in L:
            f=t-{v}; a,b,c=sorted(f); s=orient(X[a],X[b],X[c],X[v]); cnt[f].append(s>0)
    for f,s in cnt.items():
        if f in top: assert len(s)==1
        else: assert len(s)==2 and s[0]!=s[1]     # two tetrahedra on opposite sides
    V=sum(abs(det3(*[X[v] for v in f])) for f in top)
    assert V==vol
    return len({v for t in tets for v in t})
if __name__=='__main__':
    m=int(sys.argv[1]); runs=int(sys.argv[2]) if len(sys.argv)>2 else 3
    eps=Fr(1,10**(8*m)); rnd=random.Random(5)
    G0=None; seen=set()
    for r in range(runs):
        ch={} 
        def choice(j,k): return ch.setdefault((j,k),rnd.random()<0.5 if r else False)
        pos,T,p,free=build(m,choice,eps); G=border(T)
        if G0 is None:
            G0=G; X,out,top,lin=close(pos,G,p)
            for v in pos: X[v]=lin(pos[v])
        assert G==G0 and set(pos)<=set(X)
        n=check(X,T+out,top); seen.add(frozenset(T))
        print('m',m,'run',r,'free',len(free),'corners of T',len(pos),'border corners',len({v for f in G for v in f}),'tets',len(T),'+',len(out),'points in all',n,'different so far',len(seen),flush=True)
