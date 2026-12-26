# control: the exact convex 4 x m family (P801) seen in R^4 from an inner point: all homogeneous-machinery inputs with TRUE answer must pass
import json,pickle
from fractions import Fraction as Fr
from control2 import *
lib={k:set(map(lambda c:tuple((tuple(f),b) for f,b in c),v)) for k,v in json.load(open('library.json')).items()}
import control2; control2.lib=lib
lam=(2,3,4,9,11);h=(Fr(1,12),Fr(2,3),Fr(1),Fr(17),Fr(9,2));e=lambda i:tuple(Fr(int(i==j)) for j in range(5))
B=[e(0),e(3),e(4),e(1)]
c=lambda k:tuple(Fr(l)**k for l in lam); a=lambda i:tuple(Fr(l)**(-i)*x for l,x in zip(lam,h))
m=7;pts=[('a',i) for i in range(1-m,4)]+[('b',j) for j in range(1,5)]+[('c',k) for k in range(1,m+1)]
V5=[a(i) if t=='a' else B[i-1] if t=='b' else c(i) for t,i in pts]
# scale rays, inner point = sum
V5=[tuple(x/sum(v) for x in v) for v in V5];o=tuple(sum(v[q] for v in V5) for q in range(5))
import random;random.seed(3)
# project along o to R^4: x -> x[:4]*o4 - x4*o[:4]; orientation irrelevant (both mirror images are in the rules)
V=[tuple(v[q]*o[4]-v[4]*o[q] for q in range(4)) for v in V5]
from math import lcm
V=[tuple(int(x*lcm(*[y.denominator for y in v])) for x in v) for v in V]
ix={p:i for i,p in enumerate(pts)};mem=[(ix['a',j-k],ix['b',j],ix['c',k]) for j in range(1,5) for k in range(1,m+1) if ('a',j-k) in ix]
print('4x7 convex, rays from an inner point:',len(mem),libtest(V,mem))
