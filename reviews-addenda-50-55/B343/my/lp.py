from h4 import *
import subprocess,numpy as np,sys
from scipy.optimize import linprog
V=int(sys.argv[1]);n=V-2
types=set()
for k in range(3,n+1):
    r=n-k
    if r==0: types.add((k,(0,)*k))
    for p in range(k-1):
        for a in range(0,r//2+1 if r else 0):
            ch=[0]*k;ch[p]=a;ch[k-1]=r-a;types.add((k,tuple(ch)))
types=sorted(types);Xs=[planar(*t) for t in types]
inp=''
for X in Xs:
    inp+=f'{n} '+' '.join(str(sum(1<<c for c in range(n) if c not in(a,b) and orient(X[a],X[b],X[c])>0) if a!=b else 0) for a in range(n) for b in range(n))+'\n'
H=[list(map(int,l.split())) for l in subprocess.run(['./hc'],input=inp,capture_output=True,text=True).stdout.splitlines()]
for X,h in zip(Xs,H): assert sum(h[:3])==comb(n,5) and sum(h[3:7])==comb(n,6) and sum(h[7:])==comb(n,7)
Js=[Ej(X) for X in Xs]; c=cyc(V)
T8=[(9,7,7,5),(8,12,0,8),(8,10,4,6)]
T9=[[9,18,0,0,9],[9,16,2,2,7],[10,13,4,3,6],[11,11,5,3,6],[9,14,5,2,6],[10,12,6,2,6]]
def solve(nine):
    nt=len(types);nv=nt+3+(6 if nine else 0);A=[];b=[]
    A.append([1]*nt+[0]*(nv-nt));b.append(V*(V-1)//2)
    for j in range(len(c)):A.append([J[j] for J in Js]+[0]*(nv-nt));b.append(c[j])
    for i in range(3):A.append([h[i] for h in H]+[0]*(nv-nt));b.append(7*comb(V,7))
    for i in range(4):A.append([h[3+i] for h in H]+[-t[i]*comb(V,8) for t in T8]+[0]*(nv-nt-3));b.append(0)
    A.append([0]*nt+[1]*3+[0]*(nv-nt-3));b.append(1)
    if nine:
        for i in range(5):A.append([h[7+i] for h in H]+[0]*3+[-t[i]*comb(V,9) for t in T9]);b.append(0)
        A.append([0]*(nt+3)+[1]*6);b.append(1)
    sc=[max(map(abs,r)) for r in A]
    obj=[1 if t[0]==4 else 0 for t in types]+[0]*(nv-nt)
    R=linprog(obj,A_eq=[[x/s for x in r] for r,s in zip(A,sc)],b_eq=[y/s for y,s in zip(b,sc)],bounds=(0,None),method='highs-ds',options=dict(primal_feasibility_tolerance=1e-10))
    print('V',V,'types',nt,'nine' if nine else 'up to 8',R.status,R.fun)
    if R.status: return
    S=[i for i in range(nv) if R.x[i]>1e-9]
    M=[[F(r[i]) for i in S]+[F(y)] for r,y in zip(A,b)]
    piv=[];row=0
    for col in range(len(S)):
        p=next((q for q in range(row,len(M)) if M[q][col]),None)
        if p is None: print('dependent support');return
        M[row],M[p]=M[p],M[row];d=M[row][col];M[row]=[x/d for x in M[row]]
        for q in range(len(M)):
            if q!=row and M[q][col]: f=M[q][col];M[q]=[x-f*y for x,y in zip(M[q],M[row])]
        row+=1
    ok=all(M[q][-1]==0 for q in range(row,len(M))); x=[M[q][-1] for q in range(row)]
    print('  exact: consistent',ok,'all positive',all(v>0 for v in x),'support hulls',[types[i] if i<nt else ('w',i-nt) for i in S],'exact hull-4 weight',float(sum((v for v,i in zip(x,S) if i<nt and types[i][0]==4),F(0))))
solve(False);solve(True)
