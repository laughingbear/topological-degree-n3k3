# INDEPENDENT encoding (does not import homog.py). 4x4 grid rows/cols digits (x1,x2); 9 windows 2x2 with equal order type.
import itertools as I, sys, json
R=[(0,0),(0,1),(1,0),(1,1)]
A=[(x,y) for x in(-1,0,1) for y in(-1,0,1)]
P=['a%d%d'%p for p in A]+['b%d%d'%p for p in R]+['c%d%d'%p for p in R]
idx={p:i for i,p in enumerate(P)}
def sortsign(t):
    t=list(t);inv=sum(1 for i in range(len(t)) for j in range(i) if t[j]>t[i]);return (-1)**inv,tuple(sorted(t))
quads=list(I.combinations(range(17),4))
parent={q:(q,1) for q in quads}
def find(q):
    s=1
    while parent[q][0]!=q: s*=parent[q][1];q=parent[q][0]
    return q,s
def union(t,u):
    s1,q1=sortsign(t);s2,q2=sortsign(u);r1,x1=find(q1);r2,x2=find(q2);s=s1*x1*s2*x2
    if r1==r2: assert s==1,'sign clash'; return
    parent[r1]=(r2,s)
# 9 windows: list of 7 points in fixed order a-,a0,a+,b0,b1,c0,c1
def window(place):   # place(d) gives the 2-digit label from (x,y) letter resp. parameter value
    pt=lambda ty,l: idx['%s%d%d'%((ty,)+l)]
    out=[]
    for d in (-1,0,1): 
        x,y=(0,1) if d==-1 else (0,0) if d==0 else (1,0)
        l=place(x,y);out.append(pt('a',(l[0][0]-l[0][1],l[1][0]-l[1][1])))
    for x in (0,1): l=place(x,0);out.append(pt('b',(l[0][0],l[1][0])))
    for y in (0,1): l=place(0,y);out.append(pt('c',(l[0][1],l[1][1])))
    return out
WIN=[window(lambda x,y:((x,y),(x,y)))]
for s in I.product((0,1),(0,1)):
    WIN.append(window(lambda x,y,s=s:((x,y),s)));WIN.append(window(lambda x,y,s=s:(s,(x,y))))
import os
if os.environ.get('WINS'): WIN=[WIN[int(i)] for i in os.environ['WINS'].split(',')]
for w in WIN: assert len(set(w))==7
for w in WIN[1:]:
    for f in I.combinations(range(7),4): union([WIN[0][i] for i in f],[w[i] for i in f])
roots=sorted({find(q)[0] for q in quads});num={r:i+1 for i,r in enumerate(roots)}
def chi(*t):
    s,q=sortsign(t);r,x=find(q);return s*x*num[r]
MEM=[(idx['a%d%d'%(u[0]-v[0],u[1]-v[1])],idx['b%d%d'%u],idx['c%d%d'%v]) for u in R for v in R]
def forbid(l): return tuple(sorted({-x for x in l}))
def ok(c): return not any(-x in c for x in c)
def gpclauses():
    S=set()
    for ab in I.combinations(range(17),2):
        rest=[p for p in range(17) if p not in ab]
        for p,q,r,s in I.combinations(rest,4):
            t1=(chi(*ab,p,q),chi(*ab,r,s));t2=(chi(*ab,p,r),chi(*ab,s,q));t3=(chi(*ab,p,s),chi(*ab,q,r))
            # [pq][rs]+[pr][sq]+[ps][qr]=0 : not all three products of one sign
            for sg in (1,-1):
                for e in I.product((1,-1),repeat=3):
                    c=forbid([l for (x,y),z in zip((t1,t2,t3),e) for l in (z*x,z*sg*y)])
                    if ok(c): S.add(c)
    return S
def freeclauses():
    S=set()
    for T,U in I.combinations(MEM,2):
        com=set(T)&set(U)
        if com:
            (a,)=com;b=[p for p in T if p!=a];c=[p for p in U if p!=a]
            # crossing: b0,b1 on different sides of plane(a,c0,c1), c0,c1 on different sides of plane(a,b0,b1), and not surrounding:
            # relation l1 b0+l2 b1 = m1 c0+m2 c1 mod a, all >0. Cramer: l1 ~ [b1 c0 c1], l2 ~ -[b0 c0 c1], m1 ~ ... signs below from sum_i (-1)^i [..hat i..] v_i=0
            v=b+c;co=[(-1)**i*chi(a,*[v[j] for j in range(4) if j!=i]) for i in range(4)]
            pat=[co[0],co[1],-co[2],-co[3]]
            for s in (1,-1): S.add(forbid([s*x for x in pat]))
        else:
            for om in T+U:
                v=[p for p in T+U if p!=om];co=[(-1)**i*chi(*[v[j] for j in range(5) if j!=i]) for i in range(5)]
                pat=[x if p in T else -x for p,x in zip(v,co)]
                for s in (1,-1): S.add(forbid([s*x for x in pat]))
    return {c for c in S if ok(c)}
def circleclauses(lib):
    """lib: shape-> clauses in role positions. path roles: x=T1&T2,y=T1&T3,z,u1,u2 in T2,v1,v2 in T3. one: x=T1&T2,p1,p2,q1,q2,r1,r2,r3."""
    S={}
    for tr in I.permutations(MEM,3):
        T1,T2,T3=map(set,tr);x=T1&T2;y=T1&T3;z=T2&T3
        if len(x)==1 and len(y)==1 and not z and x!=y: parts=[x,y,T1-x-y,T2-x,T3-y];k='path'
        elif len(x)==1 and not y and not z: parts=[x,T1-x,T2-x,T3];k='one'
        else: continue
        for q in I.product(*[list(I.permutations(sorted(p))) for p in parts]):
            m=[v for w in q for v in w]
            for n,cl in enumerate(lib[k]):
                l=[chi(*[m[i] for i in f])*(1 if b else -1) for f,b in cl]
                for s in (1,-1):
                    c=forbid([s*x for x in l])
                    if ok(c): S.setdefault(c,(k,n))
    return S
