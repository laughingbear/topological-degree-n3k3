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
