from b425 import *
def rnd(rng,g,H,R=30):
    while 1:
        P=[tuple(rng.randint(-R,R) for _ in range(3)) for _ in range(4)]
        G=[(0,1,2),(0,2,3),(0,3,1),(1,3,2)]
        if all(det3(*(P[v] for v in t))>0 for t in G): break
    while len(P)<g:
        t=rng.choice(G); w=[rng.randint(1,H) for _ in range(3)]
        p=[sum(Fr(a)*P[v][i] for a,v in zip(w,t)) for i in range(3)]
        h=Fr(rng.randint(1,H),sum(w)*rng.randint(1,H)); P.append(tuple(h*x for x in p)); n=len(P)-1
        a,b,c=t; G.remove(t); G+=[(a,b,n),(b,c,n),(c,a,n)]
        for _ in range(3): flip(rng,P,G)
    for _ in range(4*g): flip(rng,P,G)
    return P,G
def flip(rng,P,G):
    t=rng.choice(G); i=rng.randrange(3); a,b,c=(t+t)[i:i+3]
    o=[x for x in G if any((x+x)[j:j+2]==(b,a) for j in range(3))][0]; d=[v for v in o if v not in(a,b)][0]
    if any(c in x and d in x for x in G): return
    if det3(P[a],P[d],P[c])>0 and det3(P[d],P[b],P[c])>0: G.remove(t);G.remove(o);G+=[(a,d,c),(d,b,c)]
tot={};n=0;worst=0;t0=time.time();longest=1
seed=0
while time.time()-t0<float(sys.argv[1]):
    seed+=1; rng=random.Random(seed); g=rng.choice([4,4,5,6,7,8,10,12,15,20]); H=rng.choice([2,5,50,1000])
    P,G=rnd(rng,g,H)
    for t in G:
        for i in range(3):
            a,b=P[t[i]],P[t[i-1]]; q=sum(x*y for x,y in zip(a,b)); c=float(q)/(float(sum(x*x for x in a))*float(sum(x*x for x in b)))**.5; longest=min(longest,c)
    C=Close(P,G,rng,rng.choice(['min','le6','any'] if g<=10 else ['min','le6']))
    assert C.new1<=12*g-16 and C.N1<=10*g-12
    if C.order!='any': assert C.new<=72*g-124
    full(C.P,C.Z,C.G,C.S); n+=1
    if C.order!='any': worst=max(worst,C.new/g)
    for k,v in C.stats.items(): tot[k]=max(tot.get(k,0),v) if k=='maxk' else tot.get(k,0)+v
print(n,'surfaces ok; worst new/g',worst,'min cos of edge angle',longest,tot)
