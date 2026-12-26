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
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def cross(a,b):return(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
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
for it in range(1500):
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
        E={q for t in part for q in I.combinations(t,2)}
        def pierce(p,q):
            x,y=[X[v] for v in p];z=[X[v] for v in q]
            if (det(*z,x)>0)==(det(*z,y)>0):return False
            return len({det(x,y,z[0],z[1])>0,det(x,y,z[1],z[2])>0,det(x,y,z[2],z[0])>0})==1
        ok&=not any(pierce(p,q) for p in E for q in f if not set(p)&set(q))
        ok&=not any(inside(X[v],[X[w] for w in t]) for v in {w for t in part for w in t} for t in part if v not in t)
    if not ok:
        print('CASE',sorted(map(sorted,K)),X,vol,volP,sg)
        # exact search for a bad cover: probe both sides next to random points of every triangle
        tr={q for t in K for q in I.combinations(sorted(t),3)};cn=Counter()
        for q in tr:
            for _ in range(200):
                w=[Q(random.randint(1,999)) for _ in range(3)];m=sum(w);p=tuple(sum(a*X[v][i] for a,v in zip(w,q))/m for i in range(3))
                nn=cross(sub(X[q[1]],X[q[0]]),sub(X[q[2]],X[q[0]]))
                e=Q(1,10**9)
                if q in hull:continue
                cn[tuple(sorted(sum(inside(tuple(a+g*e*b for a,b in zip(p,nn)),t) for t in tet) for g in(1,-1)))]+=1
        print('covers beside inner triangles',dict(cn))
    stat['cover 2, conclusion '+str(bool(ok)),V]+=1
print("D",dict(stat))
