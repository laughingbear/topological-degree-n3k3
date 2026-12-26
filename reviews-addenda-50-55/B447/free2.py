# independent of clauses: separating linear functions, exact
import numpy as np, itertools as I
from fractions import Fraction as Fr
from scipy.optimize import linprog
X=[[6844, 66448, 65381, -35540], [77908, 26369, -44297, -35677], [151, -52623, 63251, 56835], [-88175, 10172, -11551, 44590], [-48975, -9750, -62850, -59636], [-24563, 14354, 64475, 70950], [-83928, -37459, 38613, -7880], [61941, 43242, 64428, -11933], [-55991, 82011, 11754, -1017], [35237, -48381, 30062, 74255], [-63037, -17169, -45594, -60439], [-8116, -71961, -33891, -60060]]
W=[(0,0),(0,1),(1,0),(1,1)]
M=[(W.index((u[0]^v[0],u[1]^v[1])),4+i,8+j) for i,u in enumerate(W) for j,v in enumerate(W)]
ok=0
for S,T in I.combinations(M,2):
    sh=list(set(S)&set(T));a=[p for p in S if p not in sh];b=[p for p in T if p not in sh]
    A=[[-x/1e5 for x in X[p]]+[1] for p in a]+[[x/1e5 for x in X[p]]+[1] for p in b]
    r=linprog([0]*4+[-1],A_ub=A,b_ub=[0]*len(A),A_eq=[[x/1e5 for x in X[p]]+[0] for p in sh] or None,b_eq=[0]*len(sh) or None,bounds=[(-1,1)]*4+[(None,None)])
    f=[Fr(round(c*10**6)) for c in r.x[:4]]
    if sh:
        s=X[sh[0]];k=max(range(4),key=lambda i:abs(s[i]));f[k]=-sum(f[i]*s[i] for i in range(4) if i!=k)/s[k]
    d=lambda p:sum(c*x for c,x in zip(f,X[p]))
    assert all(d(p)==0 for p in sh) and all(d(p)>0 for p in a) and all(d(p)<0 for p in b)
    ok+=1
print('pairs strictly separated, exact:',ok)
