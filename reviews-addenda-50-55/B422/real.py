# real shapes must satisfy my axioms; real (iii) cases must satisfy the full 7-corner system 
import random,itertools as I,collections
import ex,fin_lib as fl
def det5(P,t):
    from sympy import Matrix
    a=P[t[0]]; M=[[P[i][k]-a[k] for k in range(4)] for i in t[1:]]
    return int(Matrix(M).det(method='berkowitz'))
def ok(m,P,pts):
    v={}
    for c,k in m.v.items(): d=det5(P,[pts[i] for i in c]); assert d; v[k]=d>0
    bad=sum(not any(v[abs(l)]==(l>0) for l in c) for c in m.cl); return bad
rng=random.Random(7); n9=0; r3=collections.Counter()
while n9<40 or sum(r3.values())<60:
    P=ex.cyclic(range(7))
    while len(P)<13:
        Q=(ex.sew if rng.random()<.5 else ex.lex)(P,rng)
        if Q is None: break
        P=Q
    n=len(P)
    if n<9: continue
    if n9<40: m=fl.M(list(range(9))); assert ok(m,P,rng.sample(range(n),9))==0; n9+=1
    F=ex.hull(P,range(n)); d=ex.edeg(F)
    for x in range(n):
        G=ex.hull(P,[i for i in range(n) if i!=x]); D=[set(T) for T in G if T not in F]; at=collections.Counter(v for T in D for v in T)
        for u,v in I.combinations([i for i in range(n) if i!=x and at[i]==2],2):
            T=[T for T in D if {u,v}<=T]
            if len(T)==1 and d[(u,v)]==5:
                p,q=T[0]-{u,v}; a,=[y for S in D if u in S and v not in S for y in S-{p,q,u}]; b,=[y for S in D if v in S and u not in S for y in S-{p,q,v}]
                res=[]
                for ring in (('a','b'),('b','a')):
                    m=fl.M(['x','p','q','u','v','a','b']); fl.group(m,'a','u','v','b',ring); res.append(ok(m,P,[x,p,q,u,v,a,b])==0)
                assert sum(res)==1; r3[tuple(res)]+=1
print('9-corner parts ok',n9,'real (iii) cases ok, by ring order',dict(r3))
