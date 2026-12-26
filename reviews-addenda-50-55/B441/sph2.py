from sph import *
import sys,math
def striped(m):
    N=2*m+1;S=defaultdict(list)
    for i in range(1,N):
        for j in range(1,N): S[(i+j)//4].append((('a',i),('a',i+1),('b',j),('b',j+1)))
    K=[];J=[t for k in S for t in S[k]]
    for k in S: K+=[tuple(sorted(f+(('c',k),))) for f in bd(S[k])]
    K+=[tuple(sorted(f+(('o',0),))) for f in bd(J)]
    K=set(K)
    for k in range(m):
        t=(('a',1),('a',2),('b',4*k+3)) if 4*k+4<=2*m else (('a',4*k+4-2*m),('b',2*m),('b',2*m+1))
        for c in(k,k+1):
            x=tuple(sorted(t+(('c',c),)));assert x in K;K.discard(x)
        for g in itertools.combinations(t,2): K.add(tuple(sorted(g+(('c',k),('c',k+1)))))
    return sorted(K)
def rule3(m,seed,M=1):
    r=random.Random(seed);R=rays(m,M);q=4*(M+m);S=defaultdict(list)
    for j in range(1,m):
        for k in range(1,m):
            e=j-k;i=3*(e//3)
            if e%3==2:
                i=e+1 if j==1 else (r.choice((e-2,e+1)) if j<=m-2 and 2<=k<=m-2 else e-2)
            S[i].append((('B',j),('B',j+1),('C',k),('C',k+1)))
    K=[]
    for i in S:
        A=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1);R['A',i]=A
        for f,o in bd(S[i]).items():
            if det4([R[x] for x in f]+[A])*det4([R[x] for x in f]+[R[o]])>0:K.append(tuple(sorted(f+(('A',i),))))
    return K+[tuple(sorted(f+(('O',0),))) for f in bd(K)]
def flipshort(n,seed,target=.305):
    """P743: 2-3 and 3-2 moves from the cyclic sphere towards short edges; energy sum deg^2 + pull to F=target V^2"""
    r=random.Random(seed);deg=defaultdict(int);tri=defaultdict(list);edg=defaultdict(set);K=set()
    def ad(t):
        K.add(t)
        for f in itertools.combinations(t,3): tri[f].append(t)
        for f in itertools.combinations(t,2): edg[f].add(t)
    def rm(t):
        K.discard(t)
        for f in itertools.combinations(t,3): tri[f].remove(t)
        for f in itertools.combinations(t,2): edg[f].discard(t)
    for t in cyclic(n): ad(t)
    Tm=target*n*n;d=lambda a,b:len(edg[(a,b) if a<b else (b,a)])
    steps=int(sys.argv[1])*n;L=list(K)
    for s in range(steps):
        T=30*(1-s/steps)**2+.05
        if s%200==0:L=list(K)
        t=r.choice(L)
        if t not in K:continue
        i=r.randrange(4);f=t[:i]+t[i+1:];a,b=tri[f];x=(set(a)-set(f)).pop();y=(set(b)-set(f)).pop();xy=(min(x,y),max(x,y))
        F=len(K)
        if edg[xy] and F-1<Tm: continue
        if not edg[xy]:
            # new degrees: f-edges -1, x/y-f edges +1, xy 3
            dE=sum(1-2*d(*g) for g in itertools.combinations(f,2))+sum(2*d(z,w)+1 for z in f for w in xy)+9
            dE+=8*(abs(F+1-Tm)-abs(F-Tm))
            if any(d(*g)<=3 for g in itertools.combinations(f,2)):continue
            if dE<=0 or r.random()<math.exp(-dE/T/4):
                rm(a);rm(b)
                for g in itertools.combinations(f,2):ad(tuple(sorted(g+xy)))
        else:
            for g in itertools.combinations(f,2):
                if d(*g)==3:
                    z=(set(f)-set(g)).pop();h=tuple(sorted(xy+(z,)))
                    if tri[h]:continue
                    o=list(edg[g])
                    if {v for q in o for v in q}!=set(f)|set(xy):continue
                    dE=-9+sum(2*d(*e)+1 for e in itertools.combinations(h,2))+sum(1-2*d(u,w) for u in g for w in h)+8*(abs(F-1-Tm)-abs(F-Tm))
                    if dE<=0 or r.random()<math.exp(-dE/T/4):
                        for q in o:rm(q)
                        for w in g:ad(tuple(sorted(h+(w,))))
                    break
    return sorted(K)
def stay(K):
    deg=defaultdict(int)
    for t in K:
        for f in itertools.combinations(t,2):deg[f]+=1
    out=[]
    for key in (lambda p,q:(min(p,q),max(p,q)),lambda p,q:p+q,lambda p,q:max(p,q)):
        s=0;side=defaultdict(list)
        for t in K:
            a,b,c,d=t
            P=max((((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))),key=lambda e:key(deg[e[0]],deg[e[1]]))
            for f in itertools.combinations(t,3):
                side[f].append(next(e for e in P if e[0] in f and e[1] in f))
        out.append(sum(x[0]==x[1] for x in side.values())/len(side))
    return out
if __name__=='__main__':
    def go(name,K):
        if len(K)<4000:check(K)
        f=feats(K);deg=defaultdict(int)
        for t in K:
            for e in itertools.combinations(t,2):deg[e]+=1
        print(name.ljust(15),' '.join(f'{k}={v:.3f}' if isinstance(v,float) else f'{k}={v}' for k,v in f.items()),'D=%d'%max(deg.values()),'stay %.2f %.2f %.2f'%tuple(stay(K)),flush=True)
    for m in(8,16,46):go('P822 rule2 m=%d'%m,p822(m))
    for m in(6,12,24):go('rule3 m=%d'%m,rule3(m,1))
    for m in(2,8,26):go('striped m=%d'%m,striped(m))
    for n in(12,40,140):go('cyclic',cyclic(n))
    for n in(12,40,140):go('sewn',sewn(n,1))
    for n in(20,64):go('polygons',polys(n,n))
    for n in(20,40,80):go('flips short',flipshort(n,1))
