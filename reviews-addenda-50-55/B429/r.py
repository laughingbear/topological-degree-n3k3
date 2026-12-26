import random, itertools as I
from fractions import Fraction as Q
from collections import Counter,defaultdict
random.seed(429)
# ---------- spheres by bistellar moves
def cyc(n): # boundary of cyclic 4-polytope, Gale evenness
    out=[]
    for a in range(n):
        for b in range(a+1,n):
            s={a,(a+1)%n,b,(b+1)%n}
            if len(s)==4: out.append(frozenset(s))
    return set(out)
def moves(K,steps,V=None):
    K=set(K); n=max(max(t) for t in K)+1
    for _ in range(steps):
        r=random.random()
        if r<.25 and (V is None or n<V):
            t=random.choice(sorted(map(sorted,K)));K.remove(frozenset(t))
            for q in I.combinations(t,3):K.add(frozenset(q)|{n})
            n+=1
        else:
            tr=defaultdict(list);ed=defaultdict(list)
            for t in K:
                for q in I.combinations(sorted(t),3):tr[q].append(t)
                for q in I.combinations(sorted(t),2):ed[q].append(t)
            if r<.6:
                q=random.choice(sorted(tr));a,b=tr[q];x,=a-set(q);y,=b-set(q)
                if (min(x,y),max(x,y)) in ed: continue
                K-={a,b}
                for e in I.combinations(q,2):K.add(frozenset(e)|{x,y})
            else:
                c=[e for e in ed if len(ed[e])==3]
                if not c: continue
                e=random.choice(sorted(c));w=frozenset().union(*ed[e])-set(e)
                if len(w)!=3 or tuple(sorted(w)) in tr: continue
                K-=set(ed[e])
                for z in e:K.add(w|{z})
    return K
def testA(K):
    deg=Counter();tr=set()
    for t in K:
        for e in I.combinations(sorted(t),2):deg[e]+=1
        for e in I.combinations(sorted(t),3):tr.add(e)
    F=len(K);V=len({v for t in K for v in t});assert len(deg)-F==V and 2*F<=V*V
    N={};T={};H={};mx=max(deg.values())+2
    for D in range(3,mx+1):
        T[D]=[q for q in tr if all(deg[e]<D for e in I.combinations(q,2))]
        H[D]=sum(d>=D for d in deg.values());N[D]=0
        for t in K:
            a,b,c,d=sorted(t)
            N[D]+=not any(deg[e]>=D and deg[f]>=D for e,f in(((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))))
        assert len(T[D])<=2*N[D]<=4*len(T[D])+8*H[D] and H[D]*D<=6*F
        # greedy maximal disjoint family, T_D first
        use=set();M=0;inT=0
        for q in T[D]+sorted(tr):
            es=set(I.combinations(q,2))
            if not es&use:use|=es;M+=1;inT+=all(deg[e]<D for e in es)
        assert M*(3*D-5)>=len(T[D]) and M<=len(T[D])+H[D]
    for D in N:
        for D2 in N:
            if D2>=D: assert N[D]<=N[D2] and D2*N[D]<=2*D2*len(T[D2])+24*F
    return V
c=0
for n in range(5,16): pass
for _ in range(0): testA(moves(cyc(random.randint(5,9)),random.randint(5,60)));c+=1
print("A ok spheres",c)
# ---------- B case I by signs. columns = eigenvalue places; mult m; coefficient of double when a member of it is dropped is free
def okseq(s):
    z=[x for x in s if x]
    return len(z)>=3 and z[0]>0 and z[-1]>0 and min(z)<0
for part in [(2,2,1),(2,1,1,1),(1,)*5]:
    bad=0;n=0
    for order in set(I.permutations(part)):
        simple=[i for i,m in enumerate(order) if m==1];dbl=[i for i,m in enumerate(order) if m==2]
        for s in I.product((-1,0,1),repeat=len(simple)):
            n+=1;S=dict(zip(simple,s))
            allj=all(any(okseq([0 if i==j else(S[i] if i in S else dict(zip(dbl,d))[i]) for i in range(len(order))])
               for d in I.product((-1,0,1),repeat=len(dbl))) for j in simple)
            bad+=allj
    print("B I",part,n,"surviving",bad)
# ---------- B case II exact 5x5, all types
def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
def mv(A,v):return [sum(a*b for a,b in zip(r,v)) for r in A]
def inv(A):
    n=5;M=[[Q(x) for x in r]+[Q(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        p=next((k for k in range(i,n) if M[k][i]),None)
        if p is None:return None
        M[i],M[p]=M[p],M[i];x=M[i][i];M[i]=[a/x for a in M[i]]
        for k in range(n):
            if k!=i and M[k][i]:
                x=M[k][i];M[k]=[a-x*b for a,b in zip(M[k],M[i])]
    return [r[n:] for r in M]
def openhalf(vs):
    if any(v==(0,0) for v in vs):return False
    cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
    # vectors in an open half plane iff some v is clockwise-extreme and none opposite
    for e in vs:
        if all(cr(e,v)>0 or(cr(e,v)==0 and e[0]*v[0]+e[1]*v[1]>0) for v in vs):return True
    return False
def blk(kind):
    r=lambda pos:random.choice([Q(1,3),Q(1,2),Q(2,3),Q(3,2),Q(2),Q(3),Q(5,2),Q(4,5)])*(1 if pos else -1)
    G=[[Q(i==j) for j in range(5)] for i in range(5)]
    if kind in('++','+-','--','-1+'):
        while 1:
            m=r(kind=='++');n=r(kind!='--')
            if kind=='-1+':m=Q(-1)
            if m!=n:break
        G[3][3]=m;G[4][4]=n
    elif kind[:3]=='sca':G[3][3]=G[4][4]=r(kind[3]=='+')
    elif kind[:3]=='jor':G[3][3]=G[4][4]=r(kind[3]=='+');G[3][4]=Q(1)
    elif kind=='cplx':
        a,b=random.choice([(1,1),(1,2),(-1,1),(2,-1),(0,2)]);G[3][3]=G[4][4]=Q(a,2) if random.random()<.5 else Q(a);G[3][4]=-Q(b);G[4][3]=Q(b)
        if G[3][3]**2+b*b==1:G[4][3]*=2;G[3][4]*=2
    elif kind=='rot':G[3][3]=G[4][4]=Q(3,5);G[3][4]=-Q(4,5);G[4][3]=Q(4,5)
    elif kind[:3]=='211':G[2][3]=Q(1);G[4][4]=r(kind[3]=='+') if kind!='211m1' else Q(-1)
    elif kind=='311':G[2][3]=G[3][4]=Q(1)
    elif kind=='221':G[1][3]=G[2][4]=Q(1)
    return G
T=70;J=7
for kind in ['rot']:
    hist=Counter()
    for _ in range(25 if kind not in('++','+-','jor+','211+','311') else 250):
        G=blk(kind)
        Gi=inv(G);P={0:[[Q(i==j) for j in range(5)] for i in range(5)]}
        for t in range(1,T+J+1):P[t]=mm(P[t-1],G);P[-t]=mm(P[1-t],Gi)
        c=[Q(random.randint(-9,9)) for _ in range(5)];h=[Q(random.randint(-9,9)*10**random.randint(0,1),random.randint(1,9)) for _ in range(5)]
        C={t:mv(P[t],c) for t in P};H={t:mv(P[t],h) for t in P}
        # image of G-I has dim 2: pick two coordinates separating it
        cols=[[G[i][j]-(i==j) for i in range(5)] for j in range(5)]
        pr=next((a,b) for a,b in I.combinations(range(5),2) if any(x[a]*y[b]-x[b]*y[a] for x in cols for y in cols))
        d=lambda x,y:(x[pr[0]]-y[pr[0]],x[pr[1]]-y[pr[1]])
        base=[d(C[t],C[0]) for t in range(-T,T+1) if t]
        n=0
        if openhalf(base):
            for j in range(-J,J+1):
                n+=openhalf(base+[d(H[-j+v],H[-j]) for v in range(-T,T+1) if v])
        hist[n]+=1
    print("B II",kind,dict(sorted(hist.items())))
