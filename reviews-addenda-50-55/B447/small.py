import itertools as I,time
from f2 import *
from pysat.solvers import Glucose4
g=G();f=F();e=E(W1+W2)
def sat(cs,S=Cadical153):
    s=S(bootstrap_with=cs); return s.solve()
print('glucose all',sat(g+f+e,Glucose4),'F1',sat(g+[c for c in f if len(c)==4]+e,Glucose4))
WW=W1+W2
f1=[c for c in f if len(c)==4]
# minimal window subsets
for k in range(2,8):
    un=[d for d in I.combinations(range(8),k) if not sat(g+f+E([WW[i] for i in d]))]
    print(k,'windows: unsat subsets',len(un),un[:6],flush=True)
    if un: break
# which points can be deleted, keep all windows restricted
def onpts(cs,K):
    return [c for c in cs if all(set(inv[abs(l)])<=K for l in c)]
inv={v:s for s,v in var.items()}
names=[t+str(w[0])+str(w[1]) for t,w in P]
for k in (1,2,3,4):
    for D in I.combinations(range(12),k):
        K=set(range(12))-set(D)
        if not sat(onpts(g+f+e,K)): print('unsat without',[names[i] for i in D],flush=True)
