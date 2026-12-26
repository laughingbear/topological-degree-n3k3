# exact check of the counterexample to Lemma P1 (own program)
from fractions import Fraction as F
from itertools import combinations
import sympy as sp
dirs=[(1,0),(0,1),(-1,-1)]
rz=[[(2,2),(2,-1),(7,1)],[(2,3),(3,-1),(8,1)],[(3,2),(2,-3),(9,-1)]]
P=[];H=[];
for k in range(3):
    for r,z in rz[k]:
        P.append((r*dirs[k][0],r*dirs[k][1],z)); H.append(r)
def det(M): return sp.Matrix(M).det()
print("points",P,"H",H)
bad=[q for q in combinations(range(9),4) if det([list(P[i])+[1] for i in q])==0]
print("coplanar 4-sets:",bad)
def aff(q,h):
    s=sp.Matrix([list(P[i])+[1] for i in q]).LUsolve(sp.Matrix([h[i] for i in q])); return s
pieces=set()
for q in combinations(range(9),4):
    s=aff(q,H); v=[H[i]-(sp.Matrix([list(P[i])+[1]])*s)[0] for i in range(9)]
    if min(v)>=0: pieces.add(tuple(i for i in range(9) if v[i]==0))
print("lower faces (pieces):",pieces)
# members: near edge of half plane k (points 3k,3k+1) with far corner of half plane k-1
mem=[tuple(sorted((3*k,3*k+1,3*((k-1)%3)+2))) for k in range(3)]
print("members",mem,[ [p for p in pieces if set(t)<=set(p)] for t in mem])
# axis point 0=(0,0,0): ray in half plane k direction towards far corner: does it meet the near edge?
for k in range(3):
    (r1,z1),(r2,z2),(r3,z3)=rz[k]
    # s*(r3,z3) on segment 1-2
    s,l=sp.symbols('s l'); sol=sp.solve([s*r3-(r1+l*(r2-r1)), s*z3-(z1+l*(z2-z1))],[s,l]); print("half plane",k,"near edge met at l=",sol[l],"at fraction s=",sol[s],"of the far corner")
# is each member's near edge a hull edge of its piece?
# pairs/triple common heights by exact simplex via sympy-free method: Farkas = circles; use LP float + certificate
import numpy as np
from scipy.optimize import linprog
def common(ms):
    cor=sorted(set(c for t in ms for c in t)); idx={c:i for i,c in enumerate(cor)}
    n=len(cor)+4*len(ms)+1
    A=[];b=[];Ae=[];be=[]
    for j,t in enumerate(ms):
        for c in cor:
            row=np.zeros(n); row[len(cor)+4*j:len(cor)+4*j+4]=list(P[c])+[1]; row[idx[c]]-=1
            if c in t: Ae.append(row);be.append(0)
            else: row[-1]=1; A.append(row); b.append(0)
    c=np.zeros(n);c[-1]=-1
    r=linprog(c,A_ub=np.array(A),b_ub=b,A_eq=np.array(Ae),b_eq=be,bounds=[(None,None)]*(n-1)+[(None,1)])
    return -r.fun
print("pairs gap",[common([mem[i],mem[j]]) for i,j in combinations(range(3),2)],"triple gap",common(mem))
