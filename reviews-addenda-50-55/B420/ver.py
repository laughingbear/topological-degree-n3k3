import sys,t3; from fractions import Fraction as Fr
import numpy as np; from scipy.optimize import milp,LinearConstraint
for fn in sys.argv[1:]:
    L=[l.split() for l in open(fn) if l.startswith('BEST')][-1]; z=[Fr(x) for x in L[2:]]; n=len(z)//8
    P=[tuple(z[3*i:3*i+3]) for i in range(n)];Q=[tuple(z[3*n+3*i:3*n+3*i+3]) for i in range(n)];X=[tuple(z[6*n+2*i:6*n+2*i+2]) for i in range(n)]
    M=t3.allmembers(P,Q,X); rows=[]
    for k in((0,1),(0,2),(1,2)):
        for a in range(n):
            for b in range(n): rows.append([1*((e[k[0]],e[k[1]])==(a,b)) for e in M])
    s=milp(-np.ones(len(M)),constraints=LinearConstraint(np.array(rows),-np.inf,1),integrality=np.ones(len(M)),bounds=(0,1))
    print(fn,"n",n,"search",L[1],"exact members",len(M),"largest family",round(-s.fun),"all t>0",all(x[0]>0 for x in X))
