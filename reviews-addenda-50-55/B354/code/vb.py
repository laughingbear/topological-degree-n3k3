import sys
from b354 import *
for f in sys.argv[1:]:
    R=[l.split() for l in open(f)];n,m,h=map(int,R[0]);L=[tuple(Fr(z) for z in r) for r in R[1:]]
    P,Q,X=L[:n],L[n:n+m],L[n+m:]
    try: ev,st=full(P,Q,X,Fr(103,10000));s=check(P,Q,X,ev,st);print(f,(n,m,h),dict(s))
    except Degenerate: print(f,'degenerate')
