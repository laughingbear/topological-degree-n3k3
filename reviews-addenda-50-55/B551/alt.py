# SEARCH + exact recheck. Hubs on one line, free corners, COMMON HEIGHTS: which forbidden orders exist when some extra hubs are missing?
# bilinear: alternate two LPs (y's+heights / corners+heights). Then rationalise and check in fractions.
import random,sys,time,itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
def solve(U,members,rng,rounds=60):
    # U: corner-> (u1,u2); members: list (time,c1,c2). returns exact config or None
    cs=list(U); hubs=sorted({m[0] for m in members}); nc=len(cs); nm=len(members)
    ci={c:i for i,c in enumerate(cs)}; hi={h:i for i,h in enumerate(hubs)}
    c34={c:[rng.uniform(-3,3),rng.uniform(-3,3)] for c in cs}
    pts=[('c',c) for c in cs]+[('h',h) for h in hubs]
    vec=lambda k,x:[U[x][0],U[x][1],c34[x][0],c34[x][1]] if k=='c' else [0,0,1,x]
    best=-9
    for r in range(rounds):
        # LP1: vars l_m(4 each), Hc, Hh, delta
        nv=4*nm+nc+len(hubs)+1; Au=[];bu=[];Ae=[];be=[]
        for mi,m in enumerate(members):
            for k,x in pts:
                row=np.zeros(nv); row[4*mi:4*mi+4]=[-z for z in vec(k,x)]; row[4*nm+(ci[x] if k=='c' else nc+hi[x])]=1
                if x in m[1:] if k=='c' else x==m[0]: Ae.append(row);be.append(0)
                else: row=-row; row[-1]=1; Au.append(row);bu.append(0)
        c=np.zeros(nv);c[-1]=-1
        s=linprog(c,Au,bu,Ae,be,bounds=[(-60,60)]*(nv-1)+[(None,1)],method='highs')
        if s.status!=0: return None
        L=[s.x[4*i:4*i+4] for i in range(nm)]
        if s.x[-1]>1e-3:
            # exact: round corners, redo with rounding of LP by solving l exactly from equalities is delicate -> certify via exact LP dual-free check
            return ('ok',{k:list(v) for k,v in c34.items()},s.x,hubs)
        # LP2: vars c3,c4 per corner, Hc,Hh,delta
        nv=2*nc+nc+len(hubs)+1; Au=[];bu=[];Ae=[];be=[]
        for mi,m in enumerate(members):
            l=L[mi]
            for k,x in pts:
                row=np.zeros(nv)
                if k=='c':
                    row[2*ci[x]]=-l[2];row[2*ci[x]+1]=-l[3];row[2*nc+ci[x]]=1; rhs=l[0]*U[x][0]+l[1]*U[x][1]
                else: row[3*nc+hi[x]]=1; rhs=l[2]+l[3]*x
                if x in m[1:] if k=='c' else x==m[0]: Ae.append(row);be.append(rhs)
                else: row=-row;row[-1]=1;Au.append(row);bu.append(-rhs)
        c=np.zeros(nv);c[-1]=-1
        s=linprog(c,Au,bu,Ae,be,bounds=[(-20,20)]*(2*nc)+[(None,None)]*(nc+len(hubs))+[(None,1)],method='highs')
        if s.status!=0: return None
        for x in cs: c34[x]=[s.x[2*ci[x]],s.x[2*ci[x]+1]]
        if r>12 and s.x[-1]<best+1e-5: return None
        best=max(best,s.x[-1])
    return None
def exact(U,members,res):
    # rational corners + heights for corners; each y_m through its three corners has one free parameter (hub height ties members with the same hub)
    _,c34,x,hubs=res; cs=list(U);nm=len(members);nc=len(cs)
    R=lambda z:F(round(z*10**7),10**7)
    Hc={c:R(x[4*nm+i]) for i,c in enumerate(cs)};Hh={h:R(x[4*nm+nc+i]) for i,h in enumerate(hubs)}
    V={c:[F(U[c][0]),F(U[c][1]),R(c34[c][0]),R(c34[c][1])] for c in cs}
    for mi,(h,p,q) in enumerate(members):
        l=[R(z) for z in x[4*mi:4*mi+4]]
        # correct l0,l1 (corners) and l2 (hub) exactly: hub: l2+l3 h=Hh ; then 2x2 for l0,l1
        l[2]=Hh[h]-l[3]*h
        a,b=V[p],V[q]; r1=Hc[p]-l[2]*a[2]-l[3]*a[3]; r2=Hc[q]-l[2]*b[2]-l[3]*b[3]
        D=a[0]*b[1]-a[1]*b[0]; l[0]=(r1*b[1]-r2*a[1])/D; l[1]=(a[0]*r2-b[0]*r1)/D
        for c in cs:
            z=Hc[c]-sum(s*t for s,t in zip(l,V[c]))
            if (z!=0) if c in(p,q) else z<=0: return False
        for g in hubs:
            z=Hh[g]-l[2]-l[3]*g
            if (z!=0) if g==h else z<=0: return False
    return True
def dirs(names,rng):   # names in order of direction, left to right
    xs=sorted(rng.sample(range(-12,13),len(names)))
    return {c:(x,-1) for c,x in zip(names,xs)}
def attempt(label,members,order,free,tries,rng,tl=25):
    t0=time.time();n=0;ok=0
    while n<tries and time.time()-t0<tl:
        n+=1; U=dirs(order,rng)
        for f in free: U[f]=(rng.randint(-12,12),rng.choice((-1,-1,1)))
        if len({tuple(np.round(np.array(u)/np.linalg.norm(u),9)) for u in U.values()})<len(U): continue
        r=solve(U,members,rng)
        if r and exact(U,members,r): ok+=1
        if ok>=3: break
    print(f"{label:75s} tries {n:4d} exact examples {ok}",flush=True)
if __name__=='__main__':
    rng=random.Random(5); o=['p',"p'","q'",'q']
    e=[(1,'p','q')]
    # Lemma N: e=1 < A=10,B=12, O far (14) ; extra hubs with free partners
    base=[(1,'p','q'),(10,"p'",'q'),(12,'p',"q'")]
    X={'gP':(5,"p'",'r1'),'gQ':(6,"q'",'r2'),'afterB_P':(15,"p'",'r3'),'afterA_Q':(16,"q'",'r4')}
    for k in range(0,5):
        for S in itertools.combinations(X,k):
            m=base+[X[s] for s in S]; attempt("N, e<A<B, extra hubs "+','.join(S),m,o,[X[s][2] for s in S],60,rng,20)
    # step 4 (V): A<O<e<B with hub a in (e,B)
    base=[(1,"p'",'q'),(3,"p'","q'"),(5,'p','q'),(9,'p',"q'")]
    attempt("V, no hub a",base,o,[],60,rng,20); attempt("V, with hub a of p' in (e,B)",base+[(7,"p'",'r1')],o,['r1'],80,rng,30)
