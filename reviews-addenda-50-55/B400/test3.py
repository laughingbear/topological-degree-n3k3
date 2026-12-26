import random, sys
from itertools import combinations as C, product
from fractions import Fraction as F
seed=int(sys.argv[1]); NS=int(sys.argv[2]); random.seed(seed)
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def psort(t):
    t=list(t); s=1
    for i in range(len(t)):
        for j in range(i): 
            if t[j]>t[i]: s=-s
    return s,tuple(sorted(t))
def neigh(X,new=True):  # every new 6-set splits 3+3
    n=len(X); g={}
    for S in C(range(n),5):
        g[S]=sg(det([[1]+X[i] for i in S]))
        if g[S]==0: return None
    for S in C(range(n),6):
        if sum((-1)**i*g[S[:i]+S[i+1:]]>0 for i in range(6))!=3: return None
    return g
def shape(n,mode):
    while 1:
        X=[]
        if mode==0: # noisy moment curve / trig curve
            ts=random.sample(range(-60,61),n); a=random.choice([0,200,3000,30000])
            X=[[1000*t,30*t*t,t**3,t**4//40] for t in ts]
            X=[[c+random.randint(-a,a) for c in x] for x in X]
            g=neigh(X)
            if g: return X,g
        else: # grow by rejection
            R=lambda:[random.randint(-1000,1000) for _ in range(4)]
            X=[R() for _ in range(5)]; tr=0; g=1
            while len(X)<n and tr<1500:
                tr+=1
                if random.random()<.5: y=R()
                else:
                    a,b=random.sample(X,2); r=random.choice([30,150,500]); y=[c+random.randint(-r,r) for c in a]
                ok=True; Y=X+[y]; m=len(X)
                # quick test on six-sets with the new corner
                gg={}
                for S in C(range(m+1),5):
                    if m in S:
                        gg[S]=sg(det([[1]+Y[i] for i in S]))
                        if not gg[S]: ok=False;break
                    elif g!=1: gg[S]=g[S]
                    else: gg[S]=sg(det([[1]+Y[i] for i in S]))
                if ok:
                    for S in C(range(m+1),6):
                        if m in S and sum((-1)**i*gg[S[:i]+S[i+1:]]>0 for i in range(6))!=3: ok=False;break
                if ok: X=Y; g=gg
            if len(X)==n: return X,g
pi=lambda L:F(24,L*(L+1)*(L+2)*(L+3)*(L+4))
DEF=[2,0,1,2,0]
stat=dict(shapes=0,stars=0,F0=0,F1=0,F2=0,F3=0,maxF0=0,maxF1=0,unclean=0,clean=0,slackmin=None,negring=0,lem3=0,places=0,bigk=0)
types=set(); syms={}
from collections import Counter
CH=Counter();SY=Counter()
def analyse(n,X,g,W):
    chi={T:sg(det([W[i] for i in T])) for T in C(range(n),4)}
    if 0 in chi.values(): return
    gs=lambda t:(lambda s,q:s*g[q])(*psort(t))
    def lam(S): # S sorted tuple -> dict
        return {S[i]:(-1)**i*g[S]*chi[S[:i]+S[i+1:]] for i in range(5)}
    # calibrate global sign with all-positive 4-simplex => +1: done by formula, orientation outward checked by degree test
    side={}; 
    for T in C(range(n),4):
        a=[v for v in range(n) if v not in T and gs(T+(v,))>0]; b=[v for v in range(n) if v not in T and v not in a]
        side[T]=(a,b)
    surf={}
    for T,(a,b) in side.items():
        if not a or not b:
            v=(a or b)[0]; surf[T]=lam(tuple(sorted(T+(v,))))[v]
    for e in C(range(n),2): assert any(set(e)<=set(T) for T in surf)
    # degree by a ray
    u=[random.randint(-10**6,10**6) for _ in range(4)]; d=0
    for T,s in surf.items():
        M=[W[i] for i in T]; D0=det(M); ok=True
        for i in range(4):
            Mi=M[:i]+[u]+M[i+1:]; x=det(Mi); assert x
            if sg(x)!=sg(D0): ok=False;break
        if ok: d+=s
    q=sum(s<0 for s in surf.values())
    ev=lambda S:sum(x>0 for x in lam(S).values())%2==0
    Spi=F(0); hole=[]
    for T,(a,b) in side.items():
        for B in (a,b):
            for v in B:
                S=tuple(sorted(T+(v,)))
                if ev(S): Spi+=pi(len(B))
                if len(B)==1: hole.append((v,T))
    H=[];
    issurf=lambda *t:tuple(sorted(t)) in surf
    sdef=0; ss=0; sj=0; j1=0
    for v,T in hole:
        l=lam(tuple(sorted(T+(v,)))); a=sum(l[i]>0 for i in T); z=4-a
        fc={i:tuple(sorted(set(T)-{i}|{v})) for i in T}
        j=sum(fc[i] not in surf for i in T); nn=sum(fc[i] in surf and l[i]<0 for i in T)
        for i in T:
            if fc[i] in surf: assert surf[fc[i]]==l[i]
        even=ev(tuple(sorted(T+(v,))))
        p5=all(x>0 for x in l.values()); p1=(a==1 and l[v]<0)
        r=0 if p5 or p1 else 1
        assert j>=1 and nn>=max(0,z-j) and nn<=min(z,4-j)
        cl=p5 or (p1 and nn==0)
        H.append((v,T,l,a,z,j,nn,even,p5,p1,r,cl)); sdef+=DEF[a]; ss+=z; sj+=j-2; j1+=j==1
    deg={e:sum(set(e)<=set(T) for T in surf) for e in C(range(n),2)}
    E3=sum(x==3 for x in deg.values()); N=len(deg)-E3
    assert len(H)==n*(n-4) and ss==n*(n-5)+4*q and sj==-2*n and j1==2*E3
    # identity, exact Lemma 1
    assert 2*n*n-12*d==F(17,2)*n-F(9,2)+F(5,2)*q+sdef+F(3,2)*Spi, (n,d,q)
    # charges
    cnt0={};cnt1={}; ch=0; charges={}
    HB={(h[0],h[1]):h for h in H}
    seats={}
    for (p,qq),k in deg.items():
        if k<4: continue
        stat['stars']+=1; stat['bigk']=max(stat['bigk'],k)
        ring={c for T in surf if p in T and qq in T for c in T}-{p,qq}; assert len(ring)==k
        fans={}
        for P,Q in ((p,qq),(qq,p)):
            fan=[h for h in H if h[0]==P and Q in h[1]]; assert len(fan)==k-2
            tr=[]
            for h in fan:
                t=tuple(sorted(set(h[1])-{Q})); assert set(t)<=ring; tr.append(t)
                ins=sum(not issurf(p,qq,*s) for s in C(t,2)); hid=issurf(P,*t)
                if h[8]: sym={(1,1):'m',(1,0):'u',(2,1):'a1',(2,0):'a2',(3,1):'bs',(3,0):'bi'}[ins,int(hid)]
                elif h[11]:
                    x=[i for i in h[1] if h[2][i]>0][0]
                    sym=({1:'Xb',0:'h'}[int(hid)] if ins==3 else 1/0) if x==Q else {(2,0):'M',(3,0):'b2'}[ins,int(hid)]
                else: sym='OM'
                seats.setdefault((P,h[1]),[]).append(sym)
            fans[P]=tr
            for s in C(sorted(ring),2):
                if issurf(p,qq,*s) and surf[tuple(sorted(s+(p,qq)))]<0:
                    stat['negring']+=1
                    f=[h for h in fan if set(s)<=set(h[1])]; assert len(f)==1 and not f[0][11]
        # tree
        tree=[T for T in C(sorted(ring),4) if any(set(B)=={p,qq} for B in side[T])]
        assert len(tree)==k-3
        tri={}
        for i,T in enumerate(tree):
            for t in C(T,3): tri.setdefault(t,[]).append(i)
        assert all(len(x)<=2 for x in tri.values())
        bd=sorted(t for t,x in tri.items() if len(x)==1); assert bd==sorted(fans[p]+fans[qq]) and len(set(bd))==2*(k-2)
        adj={i:set() for i in range(k-3)}
        for x in tri.values():
            if len(x)==2: adj[x[0]].add(x[1]);adj[x[1]].add(x[0])
        def conn(A):
            A=set(A); st=[next(iter(A))]; seen=set(st)
            while st:
                for y in adj[st.pop()]&A-seen: seen.add(y);st.append(y)
            return seen==A
        assert conn(range(k-3))
        for c in ring: assert conn([i for i,T in enumerate(tree) if c in T])
        subs=[set(A) for m in range(1,k-2) for A in C(range(k-3),m) if conn(A)]
        cor=[set().union(*(tree[i] for i in A)) for A in subs]
        for s2 in C(sorted(ring),2):
            ch2=[i for i,T in enumerate(tree) if set(s2)<=set(T)]
            if not ch2: assert not issurf(p,qq,*s2); continue
            bp=[t for t in fans[p] if set(s2)<=set(t)]; bq=[t for t in fans[qq] if set(s2)<=set(t)]
            if issurf(p,qq,*s2): assert len(bp)==len(bq)==1
            else: assert sorted((len(bp),len(bq))) in ([0,2],[0,0]),(bp,bq)
            # kind of the face T-x: p-face iff p,q-side test: x and p on opposite sides of (q+t) ...
            dg=0
            for i in ch2:
                x,y=set(tree[i])-set(s2); f=[]
                for o,z0 in ((x,y),(y,x)):
                    t=tuple(sorted(set(s2)|{z0}))
                    A,B=side[tuple(sorted(t+(qq,)))]; f.append((p in A)!=(o in A))
                dg+=f[0]==f[1]
            CH[(issurf(p,qq,*s2),len(bp)+len(bq),dg)]+=1
        for m in (3,4,5):
            for cc in C(sorted(ring),m):
                Os=[A for A,co in zip(subs,cor) if set(cc)<=co]; stat['places']+=1
                if m>3: assert set.intersection(*Os)
                else: assert any(all(set(pr)&A for A in Os) for pr in list(C(range(k-3),1))+list(C(range(k-3),2)))
        # facts
        c=0
        for T,s in surf.items():
            if s<0 and len({p,qq}&set(T))==1 and set(T)-{p,qq}<=ring: c+=6; cnt0[T]=cnt0.get(T,0)+1
        for h in H:
            if h[10] and len({p,qq}&set(h[1]))==1 and h[0] not in(p,qq) and (set(h[1])|{h[0]})-{p,qq}<=ring:
                c+=1; cnt1[h[0],h[1]]=cnt1.get((h[0],h[1]),0)+1
        for T in C(sorted(ring),4):
            for B in side[T]:
                if set(B)=={p,qq}:
                    for v in B:
                        if ev(tuple(sorted(T+(v,)))): c+=3; stat['F2']+=1
                if len(B)==3 and {p,qq}<set(B):
                    x=(set(B)-{p,qq}).pop()
                    if x in ring and ev(tuple(sorted(T+(x,)))): c+=1; stat['F3']+=1
        ch+=c
    stat['maxF0']=max([stat['maxF0'],*cnt0.values()]); stat['maxF1']=max([stat['maxF1'],*cnt1.values()])
    stat['F0']+=sum(cnt0.values()); stat['F1']+=sum(cnt1.values())
    assert stat['maxF0']<=4 and stat["maxF1"]<=4
    # seats of clean pairs
    for h in H:
        s=sorted(seats.get((h[0],h[1]),[])); j=h[5]
        if h[8]: want={1:['m']*3,2:['a1']*2+['u']*2,3:['a2']*3+['bs'],4:['bi']*4}[j]
        elif h[11]: want={3:['M']*3+['Xb'],4:['b2']*3+['h']}[j]
        else: want=None; assert set(s)=={'OM'} and len(s)<=4; types.add((h[2][h[0]],h[3],j,h[6]))
        if want: assert s==sorted(want),(s,want); stat['clean']+=1
        else: stat['unclean']+=1
    for x in seats.values(): SY.update(x)
    # Lemma 3 with random weights
    done=0
    for _ in range(400):
        al=random.uniform(-10,60);be=random.uniform(-10,31);de=random.uniform(-15,15);eps=random.uniform(-1,1);c0=2*(al+be+eps)
        best=1e9
        for lv,a,j in product((1,-1),range(5),range(1,5)):
            z=4-a
            for nn in range(max(0,z-j),min(z,4-j)+1):
                if a==4 and lv>0: continue
                p1=a==1 and lv<0
                if p1 and nn==0: continue
                r=0 if p1 else 1
                even=(a+(lv>0))%2==0
                best=min(best,al+be*z+de*(j-2)-(c0/2)*(j==1)+70*DEF[a]+21*even-4*r+nn*(151-4*be)/4)
        if best<0: continue
        R=lambda:random.uniform(-10,10)
        w={'OM':best/4,'m':(al-de-c0/2)/3,'a1':R(),'a2':R(),'M':R(),'b2':R(),'bi':(al+2*de)/4}
        w['u']=al/2-w['a1'];w['bs']=al+de-3*w['a2'];w['Xb']=al+3*be+de-3*w['M'];w['h']=al+3*be+2*de-3*w['b2']
        G=-c0*N+sum(w[s] for x in seats.values() for s in x)+ch
        rhs=eps*n*n+n*(595+4*al+5*be+2*de-c0/2)-630+G
        sl=70*(2*n*n-12*d)-rhs
        assert sl>315-1e-6,(sl)
        stat['slackmin']=sl if stat['slackmin'] is None else min(sl,stat['slackmin']); stat['lem3']+=1; done+=1
        if done>=8: break
    stat['shapes']+=1; return d
from collections import Counter
ds=Counter()
for it in range(NS):
    n=random.choice([7,7,8,8,9,10,10,11]) ; mode=random.random()<.35
    if mode: n=min(n,8)
    X,g=shape(n,int(mode))
    cen=[sum(x[i] for x in X)//n for i in range(4)]
    for wm in range(4):
        if wm==0: W=[[random.randint(-999,999) for _ in range(4)] for _ in X]
        elif wm==1: W=[[a-b for a,b in zip(x,cen)] for x in X]
        elif wm==2:
            import math
            m=[random.choice([1,2,3]),random.choice([2,3,4,5])]; W=[]; o=sorted(range(n),key=lambda i:X[i][0]); rk={v:i for i,v in enumerate(o)}
            for i in range(n):
                t=2*math.pi*rk[i]/n; W.append([round(10**6*f(k*t))+random.randint(-999,999) for k in m for f in (math.cos,math.sin)])
        else:
            y=[random.randint(-1,1)*5000 for _ in range(4)]; W=[[a-b+random.randint(-99,99) for a,b in zip(x,cen)] for x in X]; i=random.randrange(n); W[i]=[-a for a in W[i]]
        r=analyse(n,X,g,W)
        if r is not None: ds[r]+=1
print(stat); print('degrees',ds,'unclean types',len(types))

print(CH,SY)
