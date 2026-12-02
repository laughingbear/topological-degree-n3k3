import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # bundle folder (works with python3 -I)
# equality case 4S = 16b-20 of the Theorem-Q four-ordering sum; query named signs (all in the untwisted map C)
import sys, itertools
from lin import *
V=int(sys.argv[1]); b=(V-3)//2; K=16*b-20; m=lambda k:k%V
y,x,z1,z2=0,1,3,-2; Z=[z1,z2]
T=[(1,y,N,1) for N in ([],[x],Z,[x]+Z)]+[(1,x,N,1) for N in ([],[y],Z,[y]+Z)]+[(2,z1,[z2],1),(2,z1,[y,x],1),(2,z2,[],1),(2,z2,[y,x,z1],1)]
e=L(V); lits=[];nm=0
for c,u,N,sd in T:
    for _ in range(c):
        l,mm=e.termlits(u,N,sd); lits+=l; nm+=mm
cc=CardEnc.atleast(lits=lits,bound=K+nm,top_id=e.n,encoding=EncType.totalizer).clauses
S=Cadical153(bootstrap_with=e.cl+cc)
def d(*t): return e.lit(tuple(m(k) for k in t))     # literal "det(C_t0..C_t3) > 0"
named={}
for j in range(2,V-2): named[f'sig{j if j<V/2 else j-V}']=d(0,1,j,j+1)
for k in [2,3,4,5,-4,-3,-2]: named[f'tau{k}']=d(-1,0,k,1)
for j in [2,3,4,-4,-3]: named[f'p{j}']=d(-1,0,j,j+1)
for k in [3,4,5,-3,-2,-1]: named[f"tau'{k}"]=d(0,1,k,2)
for j in [3,4,-4,-3,-2]: named[f'rho{j}']=d(1,2,j,j+1)
for k in [-3,-2,-1,0,1]: named[f'tau3_{k}']=d(2,3,k,4)
for k in [0,1,2,3,4]: named[f'taum_{k}']=d(-3,-2,k,-1)
def forced(A):
    if not S.solve(assumptions=A): return 'UNSAT'
    out=[]
    for n,l in named.items():
        p=S.solve(assumptions=A+[l]); q=S.solve(assumptions=A+[-l])
        if p!=q: out.append(n+('+' if p else '-'))
    return ' '.join(out)
if __name__=='__main__':
    print('V',V,'equality case, no branch:',forced([]))
    print('(A)  tau3_1+ :',forced([named['tau3_1']]))
    print('(B)  tau3_1- :',forced([-named['tau3_1']]))
    print("(A') taum_1+ :",forced([named['taum_1']]))
    print("(B') taum_1- :",forced([-named['taum_1']]))
    print("(B)&(B')     :",forced([-named['tau3_1'],-named['taum_1']]))
