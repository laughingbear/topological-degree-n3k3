from nb import *
from math import comb
import sys,time
rng=random.Random(int(sys.argv[1])); V=int(sys.argv[2])
P=[[t,t*t,t**3,t**4] for t in range(-3,4)]
while len(P)<V:
    r=grow(P,rng,20000); assert r; P=r[0]
allc={}
for s in range(6,V+1):
    for S in it.combinations(range(V),s):
        d=deg([P[i] for i in S]); allc[S]={(S[a],S[b]):v for (a,b),v in d.items()}
print('V',V,'degrees',Counter(allc[tuple(range(V))].values()))
def ring(S,e):  # ring from own planar reading: corners whose removal can matter = triangles e+u
    return None
Es={};Fl={};G={};
phi={k:F(rng.randint(-5,5)) for k in range(3,V)}
Psi={};univ=[];stab3=0;n3=0;minus=0
for s in range(6,V+1):
    parts=[S for S in allc if len(S)==s];E=Counter();FL=Counter();g=0;ps=0
    for S in parts:
        d=allc[S]
        if max(d.values())<s-2: univ.append(s)
        fc=facets([P[i] for i in S]); nb={}
        for f in fc:
            for a,b in it.combinations(f,2): nb.setdefault((S[a],S[b]),set()).update(S[c] for c in f if c not in(a,b))
        for e,k in d.items():
            E[k]+=1; ps+=phi[k]; assert len(nb[e])==k; same=True
            if s>6:
                for x in S:
                    if x in e: continue
                    k2=allc[tuple(y for y in S if y!=x)][e]
                    if x in nb[e]:
                        FL[k,k2]+=1; assert k2>=k-1 and (k>3 or k2>=3); g+=phi[k]-phi[k2]; same&=k2==k
                    else: assert k2==k
                if k==3 and s>=7: n3+=1; stab3+=same
        # G by definition
    c=len(parts); Es[s]={k:F(E[k],c) for k in range(3,V)}; Fl[s]={q:F(v,c) for q,v in FL.items()}; G[s]=F(g,c);Psi[s]=F(ps,c)
for s in range(8,V+1):
    for k in range(3,V): assert s*Es[s-1][k]==(s-2-k)*Es[s][k]+sum(v for (j,q),v in Fl[s].items() if q==k)
    assert G[s]==(s-2)*Psi[s]-s*Psi[s-1]
    for K in ({3},{4,5},{4,6}):
        i=sum(v for (j,q),v in Fl[s].items() if j not in K and q in K);o=sum(v for (j,q),v in Fl[s].items() if j in K and q not in K)
        e=lambda t:sum(Es[t][k] for k in K)/F(t*(t-1),2)
        assert e(s-1)-e(s)==2*(i-o)/F(s*(s-1)*(s-2))
    print(s,'e3',float(Es[s][3]/F(s*(s-1),2)),'flows',{q:float(v) for q,v in sorted(Fl[s].items())})
print('all equal; stable degree-3 edges',stab3,'of',n3,'; parts without an edge of degree s-2:',Counter(univ))
