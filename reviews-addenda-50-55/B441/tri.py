import sys,itertools,time,pickle
from fam import *
m,M,c=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
t0=time.time();X=Tester(m,M,True);Z=mem(m,bool(c));n=len(Z)
bad=[t for t in itertools.combinations(range(n),3) if X.bad([Z[i] for i in t])]
N=n*(n-1)*(n-2)//6
pickle.dump((m,M,c,Z,bad,X.cache),open(f'tri_{m}_{M}_{c}.pkl','wb'))
print(m,M,c,'members',n,'bad',len(bad),'of',N,'%.2f%%'%(100*len(bad)/N),'keys',len(X.cache),'%.0fs'%(time.time()-t0),flush=True)
