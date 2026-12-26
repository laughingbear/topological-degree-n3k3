# Step 2: LP over tetrahedron pictures (degrees of its 6 edges), shape-only aggregate rules, leading order in V^2.
# Edges of a tetrahedron 0123: pairs; opposite pairs (01,23),(02,13),(03,12).
import itertools, numpy as np
from scipy.optimize import linprog
D=list(range(3,16))
pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
opp={0:5,5:0,1:4,4:1,2:3,3:2}
perms=list(itertools.permutations(range(4)))
def canon(t):
    best=None
    for p in perms:
        m={}
        for i,(a,b) in enumerate(pairs):
            a2,b2=sorted((p[a],p[b])); m[pairs.index((a2,b2))]=t[i]
        c=tuple(m[i] for i in range(6))
        if best is None or c<best: best=c
    return best
types=set()
for t in itertools.product(D,repeat=6):
    threes=[i for i in range(6) if t[i]==3]
    if len(threes)>2: continue
    if len(threes)==2 and opp[threes[0]]!=threes[1]: continue   # two degree-3 edges never share a surface triangle
    if len(set(t)-{3})>2: continue   # keep the LP small: at most two other degrees in one tetrahedron
    types.add(canon(t))
types=sorted(types); print("tetrahedron types",len(types))
nT=len(types); nk=len(D)
# variables: y_tau (tetrahedra per V^2), n_k (edges per V^2)
nv=nT+nk
Aeq=[];beq=[]
row=np.zeros(nv); row[:nT]=1; Aeq.append(row); beq.append(0.5)          # F = V^2/2
row=np.zeros(nv); row[nT:]=1; Aeq.append(row); beq.append(0.5)          # E = V^2/2
for ki,k in enumerate(D):                                              # sum over tetrahedra of degree-k slots = k n_k
    row=np.zeros(nv)
    for ti,t in enumerate(types): row[ti]=sum(1 for x in t if x==k)
    row[nT+ki]=-k; Aeq.append(row); beq.append(0)
Aub=[];bub=[]
# R1/R71: m2 <= E3
row=np.zeros(nv)
for ti,t in enumerate(types):
    if sum(1 for x in t if x==3)==2: row[ti]=1
row[nT+D.index(3)]-=1; Aub.append(row); bub.append(0)
def solve(obj,extra=[]):
    A=list(Aub)+[e[0] for e in extra]; b=list(bub)+[e[1] for e in extra]
    return linprog(obj,A_ub=np.array(A),b_ub=b,A_eq=np.array(Aeq),b_eq=beq,bounds=[(0,None)]*nv,method='highs')
def show(res,tag):
    print(tag,"status",res.status,"value",round(res.fun,6))
    n={k:res.x[nT+i] for i,k in enumerate(D) if res.x[nT+i]>1e-9}
    print("  edge shares (of V^2/2):",{k:round(2*v,4) for k,v in n.items()})
    for ti,t in enumerate(types):
        if res.x[ti]>1e-9: print("  tetra",t,round(2*res.x[ti],4))
c=np.zeros(nv); c[nT+D.index(4)]=1; c[nT+D.index(6)]=0.5
show(solve(c),"min E4+E6/2:")
# also forbid 9 and above (looking for other enemies)
c2=c.copy()
ex=[]
for k in D:
    if k>=9:
        r=np.zeros(nv); r[nT+D.index(k)]=1; ex.append((r,0))
show(solve(c,ex),"min E4+E6/2 with no degree >= 9:")
ex2=[]
for k in D:
    if k>=8:
        r=np.zeros(nv); r[nT+D.index(k)]=1; ex2.append((r,0))
show(solve(c,ex2),"min E4+E6/2 with no degree >= 8:")
