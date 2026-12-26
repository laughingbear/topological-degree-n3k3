# exact proof that all members together have no common heights: positive whole-number combination that vanishes
import json,glob,numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
for f in sorted(glob.glob('../atlas/shapes/GRID-6x8-48-*.json')):
    s=json.load(open(f)); RI=s['rays4']; M=[tuple(t) for t in s['members']]; n=len(RI); m=len(M)
    nr=[max(map(abs,r)) for r in RI]; R=[[x/nr[i] for x in RI[i]] for i in range(n)]
    rows=[(i,p) for i in range(m) for p in range(n) if p not in M[i]]; eq=[(i,p) for i in range(m) for p in M[i]]
    # find l>=0 (sum 1), q free: sum l_(i,p)(R_p.y_i - h_p) + sum q_(i,p)(R_p.y_i - h_p) = 0 for all y,h ; vertex solution
    all_=rows+eq; A=lil_matrix((4*m+n+1,len(all_)))
    for k,(i,p) in enumerate(all_):
        for j in range(4): A[4*i+j,k]=R[p][j]
        A[4*m+p,k]=-1
        if k<len(rows): A[4*m+n,k]=1
    b=np.zeros(4*m+n+1); b[-1]=1
    r=linprog(np.random.default_rng(1).random(len(all_))*np.array([1]*len(rows)+[0]*len(eq)),A_eq=A.tocsr(),b_eq=b,bounds=[(0,None)]*len(rows)+[(None,None)]*len(eq),method='highs-ds')
    if r.status: print(f,'LP status',r.status); continue
    sup=[k for k in range(len(all_)) if abs(r.x[k])>1e-9]; mem=sorted({all_[k][0] for k in sup})
    # exact kernel on the support, whole-number rays
    B=[[Fr(0)]*len(sup) for _ in range(4*m+n)]
    for c,k in enumerate(sup):
        i,p=all_[k]
        for j in range(4): B[4*i+j][c]=Fr(RI[p][j],nr[p])
        B[4*m+p][c]=Fr(-1)
    B=[x for x in B if any(x)]; piv=[]; row=0
    for c in range(len(sup)):
        q=next((t for t in range(row,len(B)) if B[t][c]),None)
        if q is None: continue
        B[row],B[q]=B[q],B[row]; d=B[row][c]; B[row]=[x/d for x in B[row]]
        for t in range(len(B)):
            if t!=row and B[t][c]:
                g=B[t][c]; B[t]=[x-g*y if y else x for x,y in zip(B[t],B[row])]
        piv.append(c); row+=1
    free=[c for c in range(len(sup)) if c not in piv]
    ok=False
    if len(free)==1:
        v=[Fr(0)]*len(sup); v[free[0]]=Fr(1)
        for t,c in enumerate(piv): v[c]=-B[t][free[0]]
        L=[v[c] for c,k in enumerate(sup) if k<len(rows)]; ok=all(x>0 for x in L) or all(x<0 for x in L)
    print(f[-8:-5],'members in the contradiction',len(mem),'kernel dim',len(free),'EXACT certificate',ok,flush=True)
