import random
from fractions import Fraction as Fr
import lp
from trace import analyse,Degenerate
from collections import Counter
# reflect: v2->-v2 exchanges f and g, t->1/t, h->h/t
def refl(P,Q,X): 
    return [(a,-b,c) for a,b,c in Q],[(a,-b,c) for a,b,c in P],[(1/t,h/t) for t,h in X]
rng=random.Random(1); n=0
while n<30:
    r=lp.attempt(rng,'','babab')
    if r is None: continue
    P,Q,X,_=r; a=analyse(P,Q,X); b=analyse(*refl(P,Q,X)); assert a['best']==b['best']; n+=1
print('reflection ok; run numbers agree', a['arg'],b['arg'])
# e distribution
c=Counter()
import numpy as np
from scipy.optimize import linprog
for w in (('','aba'),('bab',''),('','babab'),('ababa','')):
    st=Counter()
    o=lp.linprog
    def f(*a,**k):
        s=o(*a,**k); st[(s.status, None if s.x is None else (s.x[-1]>1e-6), None if s.x is None else s.x[-1]>1e-10)]+=1; return s
    lp.linprog=f
    for _ in range(300): lp.attempt(rng,*w)
    lp.linprog=o; print(w,st)
