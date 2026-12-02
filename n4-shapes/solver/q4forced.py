import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # bundle folder (works with python3 -I)
import sys, itertools
from lin import *
V=int(sys.argv[1]); b=(V-3)//2; K=16*b-20
y,x,z1,z2=0,1,3,-2; Z=[z1,z2]
T=[(1,y,N,1) for N in ([],[x],Z,[x]+Z)]+[(1,x,N,1) for N in ([],[y],Z,[y]+Z)]+[(2,z1,[z2],1),(2,z1,[y,x],1),(2,z2,[],1),(2,z2,[y,x,z1],1)]
e=L(V); lits=[];nm=0
for c,u,N,sd in T:
    for _ in range(c):
        l,m=e.termlits(u,N,sd); lits+=l; nm+=m
cc=CardEnc.atleast(lits=lits,bound=K+nm,top_id=e.n,encoding=EncType.totalizer).clauses
s=Cadical153(bootstrap_with=e.cl+cc)
c1=e.circ(range(0,5)); c2=e.circ(range(-3,2))
seen=[]
proj=c1+c2
while s.solve():
    mm=set(s.get_model()); v=tuple(1 if l in mm else -1 for l in proj); seen.append(v); s.add_clause([-l if l in mm else l for l in proj])
print(V,'4S>=16b-20: window circuit vectors:',seen)
s=Cadical153(bootstrap_with=e.cl+cc)
Wn=[k%V for k in range(-3,5)]; rel=lambda t: tuple(((q+3)%V)-3 for q in t)
for br,A in (('W1 cyc',c1),('W2 cyc',c2)):
    forced={}
    for S4 in itertools.combinations(sorted(Wn),4):
        l=e.var[S4]; p=s.solve(assumptions=A+[l]); n=s.solve(assumptions=A+[-l])
        if p!=n: forced[tuple(sorted(rel(S4)))]='+' if p else '-'
    print(' ',br,len(forced),'forced:',' '.join(f'{k}{v}' for k,v in sorted(forced.items())))
