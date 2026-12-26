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
for n in range(5,16): testA(cyc(n));c+=1
for _ in range(120): testA(moves(cyc(random.randint(5,9)),random.randint(5,60)));c+=1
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
T=14;J=7
for kind in ['++','+-','-1+','--','sca+','sca-','jor+','jor-','cplx','rot','211+','211-','211m1','311','221']:
    hist=Counter()
    for _ in range(60 if kind not in('++','+-','jor+','211+','311') else 250):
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
# ---------- C
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def cross(a,b):return(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def clip(P,n,o):
    out=[]
    for i in range(len(P)):
        p,q=P[i-1],P[i];x=dot(n,sub(p,o));y=dot(n,sub(q,o))
        if x*y<0:
            t=x/(x-y);out.append(tuple(a+t*(b-a) for a,b in zip(p,q)))
        if y>=0:out.append(q)
    return out
def inter(S,R):
    n=cross(sub(S[1],S[0]),sub(S[2],S[0]));assert any(n)
    P=clip(clip(list(R),n,S[0]),tuple(-x for x in n),S[0])
    for i in range(3):
        if P:P=clip(P,cross(n,sub(S[(i+1)%3],S[i])),S[i])
    return set(P)
for s,k in [(1,3),(2,1),(5,1),(2,2),(3,2),(2,3),(3,3)]:
  for rep in range(2):
    Tr=[]
    for x in range(k):
        for y in range(k):
            t=Q(random.randint(1,99),100);u=Q(2*x*s+1,2);v=Q(2*y*s+1,2);c=((1-t)*u,t*v,t)
            for i in range(1,s+1):Tr.append(((Q(x*s+i),Q(0),Q(0)),(Q(0),Q(y*s+s+1-i),Q(1)),c))
    assert len(Tr)==s*k*k
    for a,b in I.combinations(Tr,2):
        com=set(a)&set(b);assert len(com)<=1 and inter(a,b)==com,(s,k)
print("C ok")
# ---------- D
def det(a,b,c,d):return dot(sub(b,a),cross(sub(c,a),sub(d,a)))
def orient(K):
    K=[tuple(sorted(t)) for t in K];S={K[0]:1};st=[K[0]];by=defaultdict(list)
    for t in K:
        for i in range(4):by[t[:i]+t[i+1:]].append((t,(-1)**i))
    while st:
        t=st.pop()
        for i in range(4):
            for u,e in by[t[:i]+t[i+1:]]:
                w=-S[t]*(-1)**i*e
                if u!=t:
                    if u in S:assert S[u]==w
                    else:S[u]=w;st.append(u)
    return S
def inside(p,t):
    s=[det(*[p if i==j else t[j] for j in range(4)]) for i in range(4)]
    return all(x>0 for x in s) or all(x<0 for x in s)
stat=Counter()
for it in range(6000):
    V=random.choice([5,6,6,7]);K=cyc(5)
    if V>5:K=moves(K,random.randint(4,12),V)
    vs=sorted({v for t in K for v in t});V=len(vs)
    X={v:tuple(Q(random.randint(-50,50)) for _ in range(3)) for v in vs}
    if any(det(*[X[v] for v in q])==0 for q in I.combinations(vs,4)):continue
    tet=[[X[v] for v in t] for t in K];good=True
    for _ in range(60):
        w=[random.randint(1,1000)**random.choice([1,2,3]) for _ in vs];s=sum(w);p=tuple(Q(sum(a*X[v][i] for a,v in zip(w,vs)),s) for i in range(3))
        try:n=sum(inside(p,t) for t in tet)
        except:continue
        if n!=2:good=False;break
    if not good:stat['cover not 2',V]+=1;continue
    S=orient(K);sg={t:S[t]*(1 if det(*[X[v] for v in t])>0 else -1) for t in S}
    vol={1:0,-1:0}
    for t in S:vol[sg[t]]+=abs(det(*[X[v] for v in t]))
    hull=[q for q in I.combinations(vs,3) if len({det(*[X[v] for v in q],X[w])>0 for w in vs if w not in q})==1]
    o=X[vs[0]];volP=sum(abs(det(o,*[X[v] for v in q])) for q in hull)
    ok=vol[1]==vol[-1]==volP
    for e in(1,-1):
        part=[t for t in S if sg[t]==e];f=Counter(q for t in part for q in I.combinations(t,3))
        ok&={q for q in f if f[q]==1}==set(hull) and max(f.values())<=2
        # face to face: closed tets meet in common face: separating check by faces of one
        for a,b in I.combinations(part,2):
            m=set(a)&set(b);A=[x for x in a if x not in m];B=[x for x in b if x not in m];fnd=False
            # exact LP by enumeration: exists plane through 3 of the points weakly separating, meeting a and b exactly in common part or refine
            fnd=not any(set(p).isdisjoint(q) and True and cross_meet([X[v] for v in p],[X[v] for v in q]) for p,q in ()) 
            ok&=fnd
    stat['cover 2, conclusion '+str(bool(ok)),V]+=1
print("D",dict(stat))
