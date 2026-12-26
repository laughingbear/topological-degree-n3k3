from rule2 import *
import numpy as np
print('=====')
v=C[(1,1,1,1,1,-1,-1,1,-1)]
def pr(name,F):
    t={}
    for lab in(1,0):
        for P_,Q,R in v[lab]: t.setdefault(F(P_,Q,R),[0,0])[lab]+=1
    print(name,{k:(x[1],x[0]) for k,x in sorted(t.items())})
c1=lambda P,Q,R:P[1]-Q[1]>=R[0]-Q[0]
c2=lambda P,Q,R:P[0]-R[0]>Q[1]-R[1]
c3=lambda P,Q,R:P[0]-Q[0]>Q[1]-R[1]
pr('c1,c2',lambda P,Q,R:(c1(P,Q,R),c2(P,Q,R)))
pr('c1,c3',lambda P,Q,R:(c1(P,Q,R),c3(P,Q,R)))
pr('x,y',lambda P,Q,R:(sg(P[1]-Q[1]-R[0]+Q[0]),sg(P[0]-R[0]-Q[1]+R[1])))
# list a few with coordinates P-Q, P-R
for lab in (1,0):
    L=sorted(v[lab],key=lambda t:max(max(x) for x in t))[:25]
    print(lab,[((P[0]-Q[0],P[1]-Q[1]),(P[0]-R[0],P[1]-R[1])) for P,Q,R in L])
