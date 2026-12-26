import itertools,sys
sys.argv=['x']
src=open('/home/claude/addenda/B562/own/spheres52.py').read().split("for m in (5,6,7):")[0].replace('range(4):\n        v=[Fr','range(1):\n        v=[Fr')
exec(src)
for m in (8,10,12,16):
    K,T,G,u=build(m,1,set()); print(m,'corners T',len({c for t in T for c in t}),'tets T',len(T),flush=True)
# Example 8.1 of 55
from fractions import Fraction as Fr
s2=open('/home/claude/addenda/B562/own/shapes.py').read().split('rnd=random')[0]; exec(s2)
r=lambda x:[x[1],-x[0],-x[2],-x[3]]
D=[((-1193,327,1598,-682),(-224,-1000,40,545)),((362,-1254,-1845,-1533),(618,833,1000,573)),((190,1226,-1645,256),(1000,174,-411,816)),((-1065,588,902,-1214),(188,500,-1000,-607))]
P={};C={};n=0
for a,c in D:
    a,c=list(a),list(c)
    for j in range(4): P[n]=a;C[n]=c;n+=1;a,c=r(a),r(c)
S=Shape(P);K=S.hull(S.N);E=edges(K);print('V',n,'E',len(E),'F',len(K),'degree',[degree(K,C,u) for u in ([3,17,-29,101],[-311,7,53,19])])
x=[o*sg(det([C[i] for i in t])) for t,o in K.items()];print(x.count(1),x.count(-1))
from collections import Counter
