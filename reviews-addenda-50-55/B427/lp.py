import sys,numpy as np
from fractions import Fraction as Q
from math import comb
from scipy.optimize import linprog
from cyc import cyc
V=int(sys.argv[1]);f=sys.argv[2];use9=int(sys.argv[3]);n=V-2;m=(V-1)//2;J=(n-2)//2+1
T=[6*x//V for x in cyc(V)]
A8=[(9,7,7,5),(8,12,0,8),(8,10,4,6)]
A9=[tuple(map(int,l.split('x')[0].split())) for l in open('t9.txt') if l.strip() and l[0].isdigit() and 'x' in l]
if use9==6: A9=A9[:6]
D={}
for l in open(f):
    a,b=l.split('|');D.setdefault(tuple(map(int,a.split())),b)
K=list(D);print("V",V,"sets",len(K),"9-types",len(A9),"hull sizes",sorted({k[0] for k in K}))
A=np.array(K,float).T
rows=J+3+4+(5 if use9 else 0); A=A[:rows]
b=[Q(t) for t in T]+[Q(7*comb(V,7),V)]*3+[Q(0)]*(rows-J-3)
ex=[]
for t in A8: ex.append([0]*(J+3)+[-Q(comb(V,8),V)*x for x in t]+[0]*(rows-J-7))
if use9:
    for t in A9: ex.append([0]*(J+7)+[-Q(comb(V,9),V)*x for x in t])
# normalisation rows for type weights
norm=[[1]*3+[0]*(len(ex)-3)]+([[0]*3+[1]*len(A9)] if use9 else [])
cols=[ [Q(x) for x in k[:rows]]+[Q(0)]*len(norm) for k in K]+[[Q(x) for x in e]+[Q(r[i]) for r in norm] for i,e in enumerate(ex)]
b=b+[Q(1)]*len(norm)
sc=np.array([max(1.,max(abs(float(c[i])) for c in cols)) for i in range(len(b))])
M=np.array([[float(x) for x in c] for c in cols]).T/sc[:,None]
r=linprog(np.zeros(M.shape[1]),A_eq=M,b_eq=np.array([float(x) for x in b])/sc,method='highs-ds')
print(r.status,r.message[:80])
if r.x is None: sys.exit()
S=[i for i in range(len(r.x)) if r.x[i]>1e-11];print("support",len(S),"rows",len(b),"sum set weights",sum(r.x[i] for i in S if i<len(K)))
# exact solve on support
R=[[cols[j][i] for j in S]+[b[i]] for i in range(len(b))]
piv=[];row=0
for c in range(len(S)):
    p=next((i for i in range(row,len(R)) if R[i][c]!=0),None)
    if p is None: print("dependent col");continue
    R[row],R[p]=R[p],R[row];x=R[row][c];R[row]=[y/x for y in R[row]]
    for i in range(len(R)):
        if i!=row and R[i][c]!=0:
            y=R[i][c];R[i]=[u-y*w for u,w in zip(R[i],R[row])]
    piv.append(c);row+=1
ok=all(R[i][-1]==0 for i in range(row,len(R))) and len(piv)==len(S)
sol=[R[i][-1] for i in range(row)]
print("EXACT consistent",ok,"all weights >0",all(x>0 for x in sol))
if ok: print("exact recheck",all(sum(s*cols[j][i] for s,j in zip(sol,S))==b[i] for i in range(len(b))),"hulls used",sorted({K[j][0] for j in S if j<len(K)}), "min weight",float(min(sol)))
