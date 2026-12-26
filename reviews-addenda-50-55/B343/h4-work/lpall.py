# LP: j-counts (cyclic) + 8-corner rule (aggregate type mix of the 3 neighbourly 8-shapes) ; minimize hull-4 edges
import sys, itertools, numpy as np, json
from math import comb
from scipy.optimize import linprog
from planar import chained, jvec
from cyc import cyc_edge_vec
from sub8 import h4count
V=int(sys.argv[1]); N=V-2; maxnz=int(sys.argv[2]); hmax=int(sys.argv[3])
star=np.zeros((N-2)//2+1)
for b in range(1,V): star+=np.array(cyc_edge_vec(V,0,b))
tot=star*V/2
def comps(n,k,nz):
    for sup in itertools.combinations(range(k),nz):
        for parts in itertools.product(range(1,n+1),repeat=nz):
            if sum(parts)==n:
                s=[0]*k
                for i,p in zip(sup,parts): s[i]=p
                yield tuple(s)
cat=[];seen=set()
for h in list(range(3,hmax+1))+[N]:
    n=N-h
    if n<0: continue
    rng=[0] if n==0 else range(1,min(maxnz,h)+1)
    for nz in rng:
        for s in (comps(n,h,nz) if n>0 else [tuple([0]*h)]):
            rots=[s[i:]+s[:i] for i in range(h)]; rots+=[tuple(reversed(r)) for r in rots]
            c=min(rots)
            if (h,c) in seen: continue
            seen.add((h,c)); cat.append((h,c))
J=[];H=[];H7=[];H5=[]
T9=json.load(open('nb9_types.json'))
for h,s in cat:
    p=chained(h,list(s)); J.append(jvec(p)); c=h4count(p); H.append([c.get(k,0) for k in (3,4,5,6)]); c7=h4count(p,7); H7.append([c7.get(k,0) for k in (3,4,5,6,7)]); c5=h4count(p,5); H5.append([c5.get(k,0) for k in (3,4,5)])
J=np.array(J).T; H=np.array(H).T; H7=np.array(H7).T; H5=np.array(H5).T; n9=len(T9); types9=np.array(T9).T*comb(V,9)
types8=np.array([[9,7,7,5],[8,12,0,8],[8,10,4,6]]).T*comb(V,8)
nc=len(cat)
# variables: x (nc), w (3 weights of 8-types)
Z=lambda r,c: np.zeros((r,c))
Aeq=np.vstack([np.hstack([J,Z(J.shape[0],3+n9)]), np.hstack([H,-types8,Z(4,n9)]), np.hstack([np.zeros(nc),np.ones(3),np.zeros(n9)]),
               np.hstack([H7,Z(5,3),-types9]), np.hstack([np.zeros(nc+3),np.ones(n9)]), np.hstack([H5,Z(3,3+n9)])])
use9=len(sys.argv)<5 or sys.argv[4]!='no9'
if not use9: Aeq=np.delete(Aeq,list(range(Aeq.shape[0]-9,Aeq.shape[0]-3)),axis=0)
beq=np.concatenate([tot,np.zeros(4),[1],np.zeros(5),[1],[7*comb(V,7)]*3])
if not use9: beq=np.delete(beq,list(range(len(beq)-9,len(beq)-3)))
cost=np.concatenate([[1.0 if h==4 else 0 for h,s in cat],np.zeros(3+n9)])
res=linprog(cost,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*(nc+3+n9),method='highs')
print("rules: j-counts + 7-corner + 8-corner"+(" + 9-corner (6 types)" if use9 else ""));print("V",V,"types",nc,"status",res.status,"min hull-4 edges",None if res.status else round(res.fun,4),"of",V*(V-1)//2)
if res.status==0:
    print(" 8-type weights",np.round(res.x[nc:nc+3],4)," 9-type weights",np.round(res.x[nc+3:],4))
    for (h,s),x in zip(cat,res.x[:nc]):
        if x>1e-7: print("  ",h,s,round(x,4))
# same without the 8-corner rule, as control
res2=res
print(" control without 8-corner rule: min hull-4",round(res2.fun,4))
