import random, itertools
from fractions import Fraction as Fr
import sympy
from z3 import *
random.seed(11)
def common(fam,pts):
  "common heights by z3, exact"
  s=Solver(); H={}; 
  h=lambda p:H.setdefault(p,Real('h_%s'%str(p)))
  allp=sorted({p for t in fam for p in t},key=str)
  for i,t in enumerate(fam):
    y=[Real('y%d_%d'%(i,c)) for c in range(4)]
    for p in allp:
      v=sum(RealVal(str(x))*y[c] for c,x in enumerate(pts[p]))
      s.add(v==h(p) if p in t else v<h(p))
  return s.check()==sat
def cross(t,u,pts):
  "no common corner separation functional => cross (cones meet outside shared face)"
  s=Solver(); y=[Real('y%d'%c) for c in range(4)]
  for p in set(t)|set(u):
    v=sum(RealVal(str(x))*y[c] for c,x in enumerate(pts[p]))
    s.add(v==0 if (p in t and p in u) else (v>0 if p in t else v<0))
  return s.check()!=sat
def pak(m,M0=0):
  q=4*(M0+m); P={}
  for j in range(1,m+1):
    P['b',j]=(1,-(M0+j),0,q**(2*j-1)); P['c',j]=(1,M0+j,q**(2*j),0)
  for i in range(-m+1,m): P['a',i]=(0,0,1,Fr(q)**(2*i))
  return P
def grid(m): return {(j,k):(('a',j-k),('b',j),('c',k)) for j in range(1,m+1) for k in range(1,m+1)}
for m in (2,3,4,5):
  P=pak(m); G=list(grid(m).values())
  c=sum(cross(t,u,P) for t,u in itertools.combinations(G,2))
  print("Pak m",m,"crossing pairs",c,"of",len(G)*(len(G)-1)//2, end=" ")
  if m<=4:
    tr=list(itertools.combinations(G,3)) 
    if m==4: tr=random.sample(tr,150)
    print("triples without common heights",sum(not common(t,P) for t in tr),"of",len(tr),flush=True)
  else: print()
# random control for crossing
P={p:tuple([1]+[random.randint(-9,9) for _ in range(3)]) for t in grid(4).values() for p in t}
G=list(grid(4).values()); print("control random points crossing pairs",sum(cross(t,u,P) for t,u in itertools.combinations(G,2)))
# degenerate counterexample to the literal wording: a_i=a,b_j=b,c_k=c
P={**{('a',i):(1,1,0,0) for i in range(-9,10)},**{('b',j):(1,0,1,0) for j in range(10)},**{('c',j):(1,0,0,1) for j in range(10)}}
pt={'a':(1,1,0,0),'b':(1,0,1,0),'c':(1,0,0,1)}
print("degenerate grid: distinct triangles",len({tuple(P[p] for p in t) for t in grid(5).values()}),"common heights",common([('a','b','c')],pt))
