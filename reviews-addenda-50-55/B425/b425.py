import random, itertools, sys, time
from fractions import Fraction as Fr
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def vol(P,t): a,b,c,d=(P[i] for i in t); return det3(sub(b,a),sub(c,a),sub(d,a))
sg=lambda x:(x>0)-(x<0)
def cyc(t): i=t.index(min(t)); return t[i:]+t[:i]
class Close:
    """P: list of points (0 = centre), G: triangles, det>0. fills between G and an octahedron"""
    def __init__(s,P,G,rng,order='min',lazy=True):
        s.P=[tuple(map(Fr,p)) for p in P]; s.G=G; s.Z=[]; s.rng=rng; s.order=order
        s.g=len({v for t in G for v in t}); s.stats={'flat':0,'onplane':0,'deg3':0,'deg4plane':0,'raised':0,'maxk':0,'noraise':0}
        s.axes(); n0=len(s.P); s.step1(); s.new1=len(s.P)-n0; s.N1=len({v for t in s.S for v in t}); s.step2(); s.new=len(s.P)-n0
    def axes(s):
        while 1:
            M=[[s.rng.randint(-50,50) for _ in range(3)] for _ in range(3)]
            if det3(*M)<=0: continue
            Q=[tuple(sum(m[i]*p[i] for i in range(3)) for m in M) for p in s.P]
            used={v for t in s.G for v in t}
            if any(0 in Q[v] for v in used): continue
            ok=True
            for a,b,c in s.G:
                for u,v in((a,b),(b,c),(c,a)):
                    x=(Q[u][1]*Q[v][2]-Q[u][2]*Q[v][1],Q[u][2]*Q[v][0]-Q[u][0]*Q[v][2],Q[u][0]*Q[v][1]-Q[u][1]*Q[v][0])
                    if 0 in x: ok=False
            if ok: break
        s.P=[tuple(map(Fr,q)) for q in Q]
    def add(s,p): s.P.append(tuple(p)); return len(s.P)-1
    def tet(s,a,b,c,d):
        x=vol(s.P,(a,b,c,d)); assert x!=0,'flat tet'
        s.Z.append((a,b,c,d) if x>0 else (a,b,d,c)); return x>0
    def step1(s):
        P=s.P; two={v:s.add([2*x for x in P[v]]) for v in sorted({v for t in s.G for v in t})}
        cut={}
        def ec(u,v):
            k=(min(u,v),max(u,v))
            if k not in cut:
                a,b=P[two[k[0]]],P[two[k[1]]]; L=[]
                for i in range(3):
                    if a[i]*b[i]<0:
                        t=a[i]/(a[i]-b[i]); q=[x+t*(y-x) for x,y in zip(a,b)]; q[i]=Fr(0); L.append((t,q))
                L.sort(key=lambda z:z[0]); assert len({z[0] for z in L})==len(L)
                cut[k]=[two[k[0]]]+[s.add(q) for t,q in L]+[two[k[1]]]
            return cut[k] if k==(u,v) else cut[k][::-1]
        s.S=[]; s.axn=0
        for t in s.G:
            a,b,c=t; bd=[]
            for u,v in((a,b),(b,c),(c,a)): bd+=ec(u,v)[:-1]
            # axis points
            n=det3(P[two[a]],P[two[b]],P[two[c]]); pts=list(bd)
            for i in range(3):
                for sgn in(1,-1):
                    e=[Fr(0)]*3; e[i]=Fr(sgn)
                    l=[det3(e,P[two[b]],P[two[c]])/n,det3(P[two[a]],e,P[two[c]])/n,det3(P[two[a]],P[two[b]],e)/n]
                    if min(l)>0: h=1/sum(l); e[i]*=h; pts.append(s.add(e)); s.axn+=1
            top=[]
            for o in itertools.product((1,-1),repeat=3):
                R=[v for v in pts if all(P[v][i]*o[i]>=0 for i in range(3))]
                if len(R)<3: continue
                # order counterclockwise seen from outside : convex position
                nxt={}
                for u in R:
                    for v in R:
                        if u!=v and all(det3(P[u],P[v],P[w])>0 for w in R if w not in(u,v)): assert u not in nxt; nxt[u]=v
                assert len(nxt)==len(R),'straight corner in step 1'
                cy=[R[0]]
                while nxt[cy[-1]]!=R[0]: cy.append(nxt[cy[-1]])
                r=s.rng.randrange(len(cy)); cy=cy[r:]+cy[:r]
                top+=[(cy[0],cy[i],cy[i+1]) for i in range(1,len(cy)-1)]
            s.S+=top
            bdry=[t]+top
            for u,v in((a,b),(b,c),(c,a)):
                if u>v:u,v=v,u
                L=ec(u,v); bdry+=[(u,L[i],L[i+1]) for i in range(len(L)-1)]+[(u,v,two[v])]
            z=s.add([sum(P[v][i]*3 for v in t)/6 for i in range(3)])
            for d in bdry: s.tet(z,*d)
        assert s.axn==6
    def raise_(s,u,lam):
        w=s.add([lam*x for x in s.P[u]]); N=[]
        for t in s.S:
            if u in t:
                i=t.index(u); x,y=t[i+1:]+t[:i] if i<2 else t[:2]
                s.tet(u,w,x,y); N.append((w,x,y))
            else: N.append(t)
        s.S=N; return w
    def tri(s,poly):
        """triangulate polygon of directions, random ears, allowing straight corners"""
        P=s.P; poly=list(poly); out=[]
        n=len(poly)
        for i in range(n):
            if det3(P[poly[i-1]],P[poly[i]],P[poly[(i+1)%n]])==0: s.stats['flat']+=1
        def rec(poly):
            if len(poly)==3: return [tuple(poly)] if det3(*(P[v] for v in poly))>0 else None
            n=len(poly); idx=list(range(n)); s.rng.shuffle(idx)
            for i in idx:
                a,b,c=poly[i-1],poly[i],poly[(i+1)%n]
                if det3(P[a],P[b],P[c])<=0: continue
                if any(det3(P[a],P[b],P[w])>=0 and det3(P[b],P[c],P[w])>=0 and det3(P[c],P[a],P[w])>=0 for w in poly if w not in(a,b,c)): continue
                r=rec(poly[:i]+poly[i+1:])
                if r is not None: return [(a,b,c)]+r
            return None
        r=rec(poly); assert r is not None,'no triangulation'; return r
    def step2(s):
        first=True
        while 1:
            st={}
            for t in s.S:
                for v in t: st.setdefault(v,[]).append(t)
            assert len(s.S)==2*len(st)-4
            edges=[(t[i],t[(i+1)%3]) for t in s.S for i in range(3)]; assert len(edges)==len(set(edges)); E=set(edges); assert all((b,a) in E for a,b in E)
            for t in s.S:
                assert det3(*(s.P[v] for v in t))>0
                assert all(min(s.P[v][i] for v in t)>=0 or max(s.P[v][i] for v in t)<=0 for i in range(3)),'octant'
            ax=[v for v in st if sum(x==0 for x in s.P[v])==2]; assert len(ax)==6 and all(len(st[v])>=4 for v in ax)
            fr=[v for v in st if v not in ax]
            if not fr: break
            assert min(len(st[v]) for v in fr)<=6
            v=min(fr,key=lambda v:(len(st[v]),s.rng.random())) if s.order=='min' else s.rng.choice([v for v in fr if len(st[v])<=6] if s.order=='le6' else fr)
            nx={}
            for t in st[v]:
                i=t.index(v); x,y=(t+t)[i+1:i+3]; nx[x]=y
            u=[next(iter(nx))]
            while nx[u[-1]]!=u[0]: u.append(nx[u[-1]])
            k=len(u); assert k==len(nx); s.stats['maxk']=max(k,s.stats['maxk'])
            z=[i for i in range(3) if s.P[v][i]==0]
            if z:
                on=[i for i in range(k) if s.P[u[i]][z[0]]==0]; assert len(on)==2 and k>=4; s.stats['onplane']+=1; s.stats['deg4plane']+=k==4
                i,j=on; D=s.tri(u[i:j+1])+s.tri(u[j:]+u[:i+1])
            else:
                s.stats['deg3']+=k==3; D=s.tri(u)
            assert len(D)==k-2
            m=max(det3(s.P[v],s.P[y],s.P[w])/det3(s.P[x],s.P[y],s.P[w])+det3(s.P[x],s.P[v],s.P[w])/det3(s.P[x],s.P[y],s.P[w])+det3(s.P[x],s.P[y],s.P[v])/det3(s.P[x],s.P[y],s.P[w]) for x,y,w in D)
            if m>=1:
                s.stats['raised']+=1
                lam=(m.numerator//m.denominator)+1; mp={x:s.raise_(x,lam) for x in u}; D=[tuple(mp[x] for x in d) for d in D]
            else: s.stats['noraise']+=1
            for d in D: assert s.tet(v,*d),'orientation'
            s.S=[t for t in s.S if v not in t]+D
def check(P,tets,inner,outer):
    """inner: triangles that must be covered from outside only (or [] ), outer: outer triangles. Exact"""
    F={}
    for t in tets:
        assert vol(P,t)>0
        a,b,c,d=t
        for f in((b,c,d),(a,d,c),(a,b,d),(a,c,b)):
            f=cyc(f); assert f not in F,'face twice'; F[f]=t
    free={f for f in F if cyc((f[0],f[2],f[1])) not in F}
    want={cyc(tuple(t)) if vol(P,(len(P)-1,)+tuple(t))>0 else None for t in []}
    return free
def full(P,Z,G,S,T=None):
    # for vol: orientation of (a,b,c,d)>0 ; face (b,c,d) etc. all outward or all inward
    free=check(P,Z+(T or []),[],[])
    und=lambda s:{frozenset(f) for f in s}
    exp=und(S)|(set() if T else und(G)); assert und(free)==exp and len(free)==len(S)+(0 if T else len(G)),'border'
    V=sum(vol(P,t) for t in Z+(T or []))
    VS=sum(det3(*(P[v] for v in t)) for t in S); VG=sum(det3(*(P[v] for v in t)) for t in G)
    assert V==VS-(0 if T else VG); assert len(S)==8
    assert len(set(P[v] for t in Z for v in t))==len({v for t in Z for v in t})
