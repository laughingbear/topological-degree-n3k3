# Lemma 0 on cut maps for K(2),K(3); then a search: rank 3 system of K(2) NOT in a half-space (common line through the inside)
import sys,random,math,time
sys.argv=['x']; exec(open('rA.py').read())
try:
    import networkx as nx
    for m in (2,3):
        N,K0,K,tk=build(m);X=Cx(K);D=10**8;V=X.V;vec={('o',0):(D*D,1,0)}
        for v in V:
            if v[0]=='a':vec[v]=(v[1]*D,D-v[1]**2,D)
            if v[0]=='b':vec[v]=(v[1]*D,-D+v[1]**2,D)
            if v[0]=='c':vec[v]=((8*v[1]+3)*D,4*v[1]**2,4*D)
        S=split3(vec,V);c=0
        for W in S:
            G=nx.Graph();
            for f in X.F:
                if len(f)==3 and 0<len(f&W)<3:
                    e=[frozenset(p) for p in combinations(f,2) if len(set(p)&W)==1];G.add_edge(*e)
            assert nx.check_planarity(G)[0] and nx.node_connectivity(G)>=3;c+=1
        print('m',m,'cut graphs planar and 3-connected:',c)
except ImportError: print('no networkx')
random.seed(1);N,K0,K,tk=build(2);X=Cx(K);V=X.V;n=len(V);best=None;t0=time.time();tot=0
def score(vec):
    try:S=split3(vec,V)
    except AssertionError:return None
    if len(S)!=n*(n-1)+2:return None   # in a half-space
    return sum(not X.good(W) for W in S)
def start():
    d={}
    for v in V:
        t={'a':10-3*v[1],'c':120+3*v[1],'b':250-3*v[1],'o':262}[v[0]]+random.random()
        d[v]=(round(1e4*math.cos(math.radians(t))),round(1e4*math.sin(math.radians(t))),random.randint(-3000,3000))
    return d
while time.time()-t0<200:
    d=start();s=score(d);
    if s is None:continue
    tot+=1;fail=0
    while fail<250 and s and time.time()-t0<200:
        e=dict(d);v=random.choice(V);h=random.choice([30,300,3000]);e[v]=tuple(x+random.randint(-h,h) for x in d[v]);r=score(e)
        if r is not None and r<=s: fail=0 if r<s else fail+1; d,s=e,r
        else: fail+=1
    if best is None or s<best[0]: best=(s,d);print('bad splits',s,'of',n*(n-1)+2,'start',tot,flush=True)
    if s==0: print(d);break
T=[frozenset([('a',i),('b',j),('c',(i+j)//4)]) for i in range(1,5) for j in range(1,5) if (i+j)%4==0]
if best[0]==0: S=split3(best[1],V);print('most members cut:',max(sum(0<len(t&W)<3 for t in T) for W in S),'of',len(T))
