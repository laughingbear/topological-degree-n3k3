# own encoder against real shapes, exact integers: geometry clauses always true; rule clauses of (T,z) broken exactly when a direct computation says so; second model true for every other corner
import math,random,itertools,sys
from fractions import Fraction
from mysat import M,par
comb=itertools.combinations
def det(m):
    m=[list(r) for r in m]; n=len(m); s=1; pr=1
    for i in range(n-1):
        p=next((r for r in range(i,n) if m[r][i]),None)
        if p is None: return 0
        if p!=i: m[i],m[p]=m[p],m[i]; s=-s
        for r in range(i+1,n):
            for c in range(i+1,n): m[r][c]=(m[r][c]*m[i][i]-m[r][i]*m[i][c])//pr
            m[r][i]=0
        pr=m[i][i]
    return s*m[-1][-1]
sg=lambda x:(x>0)-(x<0); rnd=random.Random(int(sys.argv[1])); stars=nr=ng=broken=0; models={}; KK={}
for trial in range(int(sys.argv[2])):
    V=rnd.randint(8,11)
    CH=lambda Y:{T:sg(det([[1]+Y[i] for i in T])) for T in comb(range(V),5)}
    def good(c):
        for S in comb(range(V),6):
            l=[(1 if i%2==0 else -1)*c[S[:i]+S[i+1:]] for i in range(6)]
            if 0 in l or sum(l): return False
        return True
    Y=[[round(1000*f(m*2*math.pi*(i+.2*rnd.random())/V)) for m in (1,2) for f in (math.cos,math.sin)] for i in range(V)]; ch=CH(Y)
    if not good(ch): continue
    for _ in range(40):
        i=rnd.randrange(V); Z=[y[:] for y in Y]; r=rnd.choice([100,300,800]); Z[i]=[x+rnd.randint(-r,r) for x in Z[i]]; c2=CH(Z)
        if good(c2): Y,ch=Z,c2
    C=[[rnd.randint(-99,99) for _ in range(4)] for _ in range(V)]; ph={T:sg(det([C[i] for i in T])) for T in comb(range(V),4)}
    if 0 in ph.values(): continue
    X=lambda t:par(t)*ch[tuple(sorted(t))]; D=lambda t:par(t)*ph[tuple(sorted(t))]
    side=lambda T,x:X(tuple(T)+(x,))
    fac=[T for T in comb(range(V),4) if len({side(T,x) for x in range(V) if x not in T})==1]
    for p,q in rnd.sample(list(comb(range(V),2)),V*(V-1)//2):
        z=sum(p in T and q in T for T in fac)
        if 5<=z<=min(8,V-3): break
    else: continue
    if rnd.random()<.5: p,q=q,p
    L=[set(T)-{p,q} for T in fac if p in T and q in T]; 
    if len(L)<4: continue
    ring=[min(L[0])]; cur=L[0]
    while len(ring)<len(L):
        nx=(cur-{ring[-1]}).pop(); ring.append(nx); cur=[x for x in L if nx in x and x!=cur][0]
    k=len(ring)
    if k>8: continue
    if X((p,q,*ring[:3]))<0: ring=ring[:1]+ring[:0:-1]
    nm=[p,q]+ring; others=[x for x in range(V) if x not in nm]
    G=rnd.choice(others) if others else None
    if G is None: continue
    if (k,) not in models: rr=[(i,(i+1)%k) for i in range(k)]; models[k,]=M(k,rr,rr,True)
    m=models[k,]; mp=nm+[G]; tok=[]
    beyond=lambda T,z:[x for x in range(V) if x not in T and side(T,x)==z]
    lamb=lambda v,T,x:D([y for y in (v,)+tuple(T) if y!=x])*X([y for y in (v,)+tuple(T) if y!=x]+[x])*-1
    for e in (0,1):
        for t in comb(range(k),3):
            T=(nm[1-e],)+tuple(ring[i] for i in t); s=side(T,nm[e])
            if beyond(T,s)==[nm[e]]:
                pos=[x for x in (nm[e],)+T if lamb(nm[e],T,x)>0]
                kd='5' if len(pos)==5 else 'X' if pos==[nm[1-e]] else t[ring.index(pos[0])==0 and 0 or 0] if 0 else None
                if len(pos)==1 and pos[0] in ring: kd=ring.index(pos[0])
                tok.append(('K',e,t,'*'))
                if kd is not None and kd!=() : tok.append(('K',e,t,kd))
            if len({side((nm[e],)+T[1:],x) for x in range(V) if x!=nm[e] and x not in T[1:]})==1: tok.append(('H',e,t))
    for t in comb(range(k),4):
        T=tuple(ring[i] for i in t); s=side(T,p)
        if s==side(T,q) and set(beyond(T,s))=={p,q}: tok.append(('W',t))
    assert sum(x[0]=='W' for x in tok)==k-3
    nA=len(m.A); [m.T(x) for x in tok]
    for r in others:
        mp2=mp+[r]; val={}
        for key,v in m.v.items():
            if key[0]=='o': 
                if max(key[1])<len(mp2): val[v]=X([mp2[i] for i in key[1]])>0 if len({mp2[i] for i in key[1]})==5 else None
            elif key[0]=='d': val[v]=D([mp2[i] for i in key[1]])>0
            else:
                T,z=key[1],key[2]; R=[mp2[i] for i in T]; val[v]=not [x for x in beyond(R,z) if x not in nm]
        on={m.tok[x] for x in tok}
        for l in m.tok.values(): val[l]=l in on
        tr=lambda c:any(val[abs(x)] is None or val[abs(x)]==(x>0) for x in c)
        rules={id(c) for C2 in m.rl.values() for c in C2}
        if r==others[0]:
            stars+=1; KK[k]=KK.get(k,0)+1
            for c in m.A:
                if id(c) in rules: continue
                ng+=1; assert tr(c),c
            for (T,z),cl in m.rl.items():
                R=[mp2[i] for i in T]; bq=beyond(R,z)
                bad=False
                if all(x in nm for x in bq):
                    b=len(bq); ends=len({0,1}&set(T)); pq=ends==2 and T not in m.own; posT=z*D(R)>0
                    if ends and b==0 and not pq: bad|=not posT
                    if (ends or p in bq or q in bq) and b:
                        for v in bq:
                            ls=[lamb(v,R,x) for x in [v]+R]; np_=ls.count(1); bad|=np_%2==0
                            if b==1 and (ends or v in(p,q)): bad|=not(np_==5 or (np_==1 and ls[0]<0))
                    if (b or not pq) and (ends or p in bq or q in bq):
                        neg=sum(D(R[:i]+[G]+R[i+1:])*D(R)<0 for i in range(4)); bad|=posT!=(neg%2==0)
                br=not all(tr(c) for c in cl); nr+=1; broken+=br; assert br==bad,(T,z,br,bad)
        for c in m.B: assert tr(c),('second',c)
print('stars',stars,KK,'geometry clauses true',ng,'rule groups',nr,'broken, equal to direct computation',broken)
