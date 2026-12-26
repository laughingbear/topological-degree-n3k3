import sys,random,json,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from cyc import cyc
from math import comb
V=int(sys.argv[1]);f=sys.argv[2];full=len(sys.argv)>3 and sys.argv[3]=='7'
n=V-2;m=(V-1)//2;J=(n-2)//2+1
T=[6*x//V for x in cyc(V)]; assert all(6*x%V==0 for x in cyc(V))
if full: T=T+[7*comb(V,7)//V]*3
D={}
for l in open(f):
    a,b=l.split('|');v=tuple(map(int,a.split()))[:len(T)]
    if all(x<=t for x,t in zip(v,T)): D.setdefault(v,b)
K=list(D);print(len(K),"vectors; target",T)
random.seed(5)
for it in range(12):
    S=random.sample(K,min(len(K),6000))
    # favour vectors close to mean direction: keep half nearest
    A=np.array(S,float).T
    sc=np.array(T,float)
    r=milp(np.zeros(len(S)),constraints=LinearConstraint(A/ (sc[:,None]/100),np.full(len(T),100.),np.full(len(T),100.)),integrality=np.ones(len(S)),bounds=Bounds(0,m),options=dict(time_limit=40))
    print(it,r.status,flush=True)
    if r.x is not None:
        sel=[(S[i],round(x)) for i,x in enumerate(r.x) if round(x)]
        tot=[sum(c*v[j] for v,c in sel) for j in range(len(T))]
        print(sum(c for _,c in sel),tot==T,[(v[0],c) for v,c in sel])
        if tot==T:
            json.dump([dict(count=c,pts=list(map(int,D[v].split()))) for v,c in sel],open(f"mymix{V}{'_7' if full else ''}.json","w"));break
