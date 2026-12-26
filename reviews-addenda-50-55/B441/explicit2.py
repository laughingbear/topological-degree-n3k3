import itertools,numpy as np
from rulecheck import bad
from scipy.optimize import milp,LinearConstraint,Bounds
L={'top':lambda m,i:[(m-1-i,m-1),(m-i,m)],'bot':lambda m,i:[(1,1+i),(2,2+i)],'ext':lambda m,i:[(1,1+i),(m-i,m)]}
Rr={'top':lambda m,i:[(m-1,m-1-i),(m,m-i)],'bot':lambda m,i:[(1+i,1),(2+i,2)],'ext':lambda m,i:[(1+i,1),(m,m-i)]}
def best(S):
    S=sorted(S);B=[t for t in itertools.combinations(range(len(S)),3) if bad([S[i] for i in t])]
    if not B:return len(S),[]
    A=np.zeros((len(B),len(S)))
    for k,t in enumerate(B):A[k,list(t)]=1
    s=milp(-np.ones(len(S)),constraints=LinearConstraint(A,-np.inf,2),integrality=np.ones(len(S)),bounds=Bounds(0,1),options=dict(time_limit=20))
    return round(-s.fun),[S[i] for i in range(len(S)) if s.x[i]<.5]
for m in(12,14):
  for a in L:
    for b in Rr:
      S={(x,x) for x in range(1,m+1)}
      for i in range(2,m-1,2):S|=set(L[a](m,i))|set(Rr[b](m,i))
      n,rm=best(S);print(m,a,b,len(S),'->',n,'target',3*m-6,'removed',rm[:9],flush=True)
