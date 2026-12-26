import json,itertools,time
import sympy as sp
from circ import *
g=json.load(open('../GRID-7x7-47-members-no-circle.json')); R=g['rays']
mem=[tuple(m) for m in g['members']]
A=sorted({m[0] for m in mem});B=sorted({m[1] for m in mem});C=sorted({m[2] for m in mem})
for n,S in(('A',A),('B',B),('C',C)): 
    print(n,S,'rank',sp.Matrix([R[i] for i in S]).rank())
    import numpy as np
    X=np.array([R[i] for i in S],float); X/=np.linalg.norm(X,axis=1)[:,None]; print(' singular',np.linalg.svd(X)[1])
def pak(m,Mm=1):
    q=4*(Mm+m); P=[Mm+j for j in range(1,m+1)]
    off=m
    tt=[F(q)**(2*(i-off)) for i in range(2*m+1)]   # i-> index i+off
    b=[F(q)**(2*j-1)/P[j-1] for j in range(1,m+1)]; be=[F(1,p) for p in P]
    c=[F(q)**(2*k)/P[k-1] for k in range(1,m+1)]; ga=[F(1,p) for p in P]
    pos=(tt,b,be,c,ga)
    mem=[(j-k+off,j,k) for j in range(m) for k in range(m) if (j-k)%2==0]
    return pos,mem
from collections import Counter
for m in ((5,6,7) if __name__=="__main__" else ()):
    pos,mem=pak(m)
    cr=sum(crossing_nf(a,b,pos) for a,b in itertools.combinations(mem,2))
    pat=Counter()
    for T in itertools.combinations(mem,3):
        s=[sum(x==y for x,y in zip(a,b)) for a,b in itertools.combinations(T,2)]
        sh=[next((i for i in range(3) if a[i]==b[i]),None) for a,b in itertools.combinations(T,2)]
        if sum(s)<2: continue
        key=''.join('tjk'[x] if x is not None else '-' for x in sorted((x for x in sh if x is not None)))
        pat[key,circle_nf(T,pos)]+=1
    print('Pak m',m,'members',len(mem),'crossings',cr,dict(pat))
