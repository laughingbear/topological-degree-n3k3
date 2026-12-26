import sys
from itertools import combinations as C
from fractions import Fraction as Q
from collections import Counter,defaultdict
from math import comb
import numpy as np
def facets(p,S):
    F=[]
    for t in C(S,4):
        a=p[t[0]];M=[[p[i][k]-a[k] for k in range(4)] for i in t[1:]]
        def d3(c):
            m=[[r[k] for k in c] for r in M]
            return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
        N=[d3((1,2,3)),-d3((0,2,3)),d3((0,1,3)),-d3((0,1,2))]
        s=set()
        for e in S:
            if e not in t: s.add(sum(N[k]*(p[e][k]-a[k]) for k in range(4))>0)
            if len(s)>1: break
        if len(s)==1:F.append(t)
    return F
def deg(F):
    d=Counter()
    for t in F:
        for e in C(t,2): d[e]+=1
    return d
def shape(l):
    a=list(map(int,l.split()));return a[0],[a[2+4*i:6+4*i] for i in range(a[0])]
nt=l5=st=0;stab=Counter()
def lemma(p,S):
    """Lemma1, Thm2a,3a per shape, Lemma5"""
    global nt,l5
    s=len(S);F=facets(p,S);k=deg(F);tri={x for t in F for x in C(t,3)}
    assert len(k)==comb(s,2) and len(F)==s*(s-3)//2
    ring=lambda e:[x for x in S if x not in e and tuple(sorted(e+(x,))) in tri]
    Fl=Counter();E=Counter(k.values());sumE=Counter();chg=Counter()
    for x in S:
        R=[y for y in S if y!=x];G=facets(p,R);kk=deg(G);D=set(G)-set(F)
        for v in kk.values(): sumE[v]+=1
        for e in kk:
            if x in ring(e):
                assert kk[e]>=k[e]-1 and not(k[e]==3 and kk[e]<3); Fl[k[e],kk[e]]+=1
                assert kk[e]==k[e]-2+sum(set(e)<=set(t) for t in D)
                if kk[e]!=k[e]: chg[e]=1
            else: assert kk[e]==k[e]
            nt+=1
        for y in R:
            mer=Counter(tuple(sorted(y if z==x else z for z in t)) for t in F if not(x in t and y in t))
            assert (mer==Counter(G))==(k[tuple(sorted((x,y)))]==s-2); l5+=1
    for j in range(3,s+2): assert sumE[j]==(s-2-j)*E[j]+sum(v for (a,b),v in Fl.items() if b==j)
    for phi in (lambda q:q!=4,lambda q:q*q,lambda q:Q(1,q)):
        G=(s-2)*sum(phi(q)*c for q,c in E.items())-sum(phi(q)*c for q,c in sumE.items())
        assert G==sum(v*(phi(a)-phi(b)) for (a,b),v in Fl.items())
    for e in k:
        if not chg[e]: stab[k[e]]+=1
    return E,Fl
for f in sys.argv[1:]:
    L=open(f).read().split('\n')[:-1]
    for l in (L[-4:]):
        n,p=shape(l);lemma(p,range(n));st+=1
print("single shapes",st,"edge-removals",nt,"contractions",l5,"stable edges by degree",dict(stab))
n,p=shape(open('s10.txt').read().split('\n')[-2])
av={}
for s in range(7,n+1):
    e=Counter();Fl=Counter()
    for S in C(range(n),s):
        a,b=lemma(p,S) if s>=8 else (Counter(deg(facets(p,S)).values()),{})
        e.update(a);Fl.update(b)
    N=comb(n,s);av[s]=({k:Q(v,N*comb(s,2)) for k,v in e.items()},{k:Q(v,N) for k,v in Fl.items()})
from itertools import chain
for r in range(7,n):
  for K in chain.from_iterable(C(range(3,n),z) for z in (1,2,3)):
    L=sum(Q(2,s*(s-1)*(s-2))*sum(v*((b in K)-(a in K)) for (a,b),v in av[s][1].items()) for s in range(r+1,n+1))
    assert L==sum(av[r][0].get(k,0)-av[n][0].get(k,0) for k in K)
print("Thm 2(c) all parts of a 10-corner shape ok; e3 by size",{s:str(av[s][0][3]) for s in av})
