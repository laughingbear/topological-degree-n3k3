# exact small tests for items 1 and 2
import numpy as np, random, itertools as it
from collections import Counter
rnd=random.Random(5)
def dt(M):
    M=[list(r) for r in M];n=len(M);s=1;pv=1
    for i in range(n-1):
        if M[i][i]==0:
            for r in range(i+1,n):
                if M[r][i]: M[i],M[r]=M[r],M[i];s=-s;break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//pv
        pv=M[i][i]
    return s*M[-1][-1]
class Bad(Exception): pass
def facets(P,ids):   # oriented: value or_T = sign such that or*det(T sorted, other)>0
    F={}
    for f in it.combinations(ids,4):
        M=[P[i] for i in f];n=[(-1)**(c)*dt([[r[x] for x in range(5) if x!=c] for r in M]) for c in range(5)]
        sg=0;ok=True
        for l in ids:
            if l in f: continue
            v=sum(a*b for a,b in zip(n,P[l]))
            if v==0: raise Bad
            v=1 if v>0 else -1
            if sg==0: sg=v
            elif sg!=v: ok=False;break
        if ok: F[f]=sg
    return F
def ok_hull(P,V):
    F=facets(P,range(V)); return F,len({x for f in F for x in f}),len({e for f in F for e in it.combinations(f,2)})
def wrong(F,C,u):
    w=0
    for f,s in F.items():
        d=dt([C[i] for i in f])
        if d==0: raise Bad
        pr=s*(1 if d>0 else -1)
        for j in range(4):
            dj=dt([u if t==j else C[i] for t,i in enumerate(f)])
            if dj==0: raise Bad
            pr*=(1 if dj>0 else -1)*(1 if d>0 else -1)
        w+= pr<0
    return w
def degs(F): return Counter(e for f in F for e in it.combinations(f,2))
def degree(F,C,u):
    t=0
    for f,s in F.items():
        d=dt([C[i] for i in f]);a=1 if d>0 else -1
        if all(dt([u if t_==j else C[i] for t_,i in enumerate(f)])*a>0 for j in range(4)): t+=s*a
    return t
def shape(V,kind):
    N=10**4
    if kind=='sph':
        v=np.random.normal(size=(V,4));v/=np.linalg.norm(v,axis=1)[:,None];return [[N]+[int(round(x*N)) for x in r] for r in v]
    t=sorted(np.random.uniform(0,2*np.pi,V)); e=10**rnd.uniform(-2.5,-.6)
    v=np.array([[np.cos(x),np.sin(x),np.cos(2*x),np.sin(2*x)] for x in t])+np.random.normal(size=(V,4))*e
    return [[10**5]+[int(round(x*10**5)) for x in r] for r in v]
np.random.seed(3)
st=Counter()
import time;T0=time.time()
while time.time()-T0<330:
    V=rnd.choice([7,8,9,10]); P=shape(V,rnd.choice(['sph','cyc','cyc','cyc']))
    try:
        F,n,E=ok_hull(P,V)
        if n<V: continue
        full=E==V*(V-1)//2; C=[[rnd.randint(-999,999) for _ in range(4)] for _ in range(V)]
        u=[rnd.randint(-9999,9999) for _ in range(4)];u2=[rnd.randint(-9999,9999) for _ in range(4)]
        D=wrong(F,C,u); assert D==wrong(F,C,u2); st['Dindep']+=1
        dg=degs(F); d0=degree(F,C,u)
        cost={}
        sub={}
        for x in range(V):
            ids=[i for i in range(V) if i!=x]; G=facets(P,ids); sub[x]=G
            D2=wrong(G,C,u); E2=len(degs(G)); newe=E2-(E-sum(1 for e in dg if x in e)); miss=V-1-sum(1 for e in dg if x in e)
            assert D-D2>=1-newe; st['drop full' if full else 'drop missing']+=1
            if full: st['min drop %d'%(D-D2)]+=1
            if D-D2<1-miss: st['e_v = missing pairs AT v fails']+=1
            cost[x]=d0-degree(G,C,u)
            if full:
                g2=degs(G)
                for e in g2:
                    a,b=e; k=dg[e]; ka=dg[tuple(sorted((a,x)))];kb=dg[tuple(sorted((b,x)))]
                    assert g2[e]==k or g2[e]<=k+min(ka,kb)-4; st['C rule']+=1
        if full and V>=8:
            for _ in range(3):
                S=rnd.sample(range(V),3); G=facets(P,[i for i in range(V) if i not in S]); L=max(dg[tuple(sorted(e))] for e in it.combinations(S,2))
                diff=abs(sum(cost[s] for s in S)-(d0-degree(G,C,u))); B=4*(L-4)+3 if L>=4 else 3
                assert diff<=B; st['C set m=3']+=1; st['set max diff-B %d'%(diff-B)]+=1
        # addition A : add x near p along random direction, visible facets all at p
        for _ in range(4):
            p=rnd.randrange(V); q=P[p]; ot=[P[rnd.randrange(V)] for _ in range(1)][0]; eps=rnd.choice([.02,.1,.3])
            xn=[q[0]]+[int(q[i]+eps*(q[i]-ot[i])*rnd.random()+eps*q[0]*rnd.gauss(0,.3)) for i in range(1,5)]
            P2=P+[xn]; 
            vis=[f for f,s in F.items() if s*dt([P[i] for i in f]+[xn])<0]
            if not vis or any(p not in f for f in vis): continue
            F2=facets(P2,range(V+1))
            if not any(p in f for f in F2): st['p swallowed']+=1; continue
            im=[tuple(sorted(p if y==V else y for y in f)) for f in F2 if not(p in f and V in f)]
            assert sorted(im)==sorted(F); st['A bijection']+=1
            g=degs(F2)
            if len(g)==(V+1)*V//2: assert g[(p,V)]==V-1; st['B deg V-2']+=1
    except Bad: pass
print(dict(st))
