# Full exact check: stripes of width h, optional independent cell switches, one closing corner o = -(1,0,q^2,q)
from s1 import *
import random
def sphere(m,h=2,off=0,choice=None,M=1):
    """returns vectors, positively turned tetrahedra, set of members"""
    X=build(m,M); q=4*(M+m); e=2*m+2
    for i in range(-2*m-4,2*m+5): X[('A',i)]=[0,0,q**(4*m+8),q**(4*m+8+2*i)]
    X['o']=[-1,0,-q**2,-q]
    X={ (k if k!='o' else ('o',0)):v for k,v in X.items()}
    cells=defaultdict(list); sw=0
    for j in range(1,m):
        for k in range(1,m):
            d=j-k; i=h*((d-off)//h)+off
            if h==3:
                # border cells d = i'+2 = i-1 may go to stripe i' (default) or i'+3
                if d==i+2 and choice is not None:
                    sw+=1
                    if choice(j,k): i+=3
            cells[i].append(pos(X,(('B',j),('B',j+1),('C',k),('C',k+1))))
    T=[]
    for i,cs in cells.items():
        for f,s in border(cs).items():
            if len(s)==1 and orient(X,(('A',i),)+f)*s[0]>0: T.append(pos(X,(('A',i),)+f))
    fr=[(f if s[0]>0 else (f[1],f[0],f[2])) for f,s in border(T).items() if len(s)==1]
    nbad=sum(1 for s in border(T).values() if len(s)>2 or (len(s)==2 and sum(s)))
    O=[]; neg=0
    for f in fr:
        t=(('o',0),f[1],f[0],f[2])   # reversed triangle, so that the two sides cancel
        if orient(X,t)<=0: neg+=1
        O.append(t)
    return X,T+O,len(cells),nbad,neg,sw
def check(X,K,rng,trials=40):
    b=border(K); assert all(len(s)==2 and sum(s)==0 for s in b.values()),"not closed"
    assert all(orient(X,t)>0 for t in K),"turning"
    # every edge link one circle, every corner link a sphere (Euler number 2, connected through circles)
    V={v for t in K for v in t}
    el=defaultdict(list)
    for t in K:
        for a in range(4):
            for c in range(a+1,4):
                r=[t[x] for x in range(4) if x not in(a,c)]; el[frozenset((t[a],t[c]))].append(r)
    for ed,rs in el.items():
        g=defaultdict(list)
        for a,c in rs: g[a].append(c); g[c].append(a)
        assert all(len(x)==2 for x in g.values())
        st=next(iter(g)); p,c,n=None,st,0
        while True:
            nx=g[c][0] if g[c][0]!=p else g[c][1]; p,c=c,nx; n+=1
            if c==st: break
        assert n==len(g)
    for v in V:
        dv=[ed for ed in el if v in ed]; tv=sum(1 for t in K if v in t)
        assert len(dv)-3*tv//2+tv==2
    # cover number at random vectors: count cones containing them
    ks=sorted(V); cov=set()
    for _ in range(trials):
        ch=rng.sample(ks,4); y=[sum(X[v][a]*rng.randint(1,99)*rng.choice([1,1,-1]) for v in ch) for a in range(4)]
        n=0
        for t in K:
            ok=True
            for r in range(4):
                M=[X[v] for v in t]; M[r]=y
                if det(M)<=0: ok=False; break
            n+=ok
        cov.add(n)
    return len(V),len(el),len(K),cov
if __name__=="__main__":
    rng=random.Random(5)
    for m in range(3,13):
        X,K,na,nb,neg,_=sphere(m)
        r=check(X,K,rng,12 if m>7 else 30)
        tr=border(K); mem=[(j,k) for j in range(1,m+1) for k in range(1,m+1) if (('A',j-k),('B',j),('C',k)) in tr and (j-k)%2==0]
        print("width 2: m",m,"V,E,F,cover",r,"members",len(mem),"m^2//2",m*m//2,"V^2/18",round(r[0]**2/18,1),"bad",nb,neg)
    for m in range(4,12):
        for off in (0,1,2):
            X,K,na,nb,neg,sw=sphere(m,3,off,lambda j,k:rng.random()<.5)
            if nb or neg: print("width 3 FAIL m",m,off,nb,neg); continue
            print("width 3: m",m,"off",off,"switch cells",sw,"V,E,F,cover",check(X,K,rng,8))
