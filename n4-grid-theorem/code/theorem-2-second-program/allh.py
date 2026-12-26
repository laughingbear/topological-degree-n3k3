import json,glob,numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from fractions import Fraction as Fr
import sys; sys.path.insert(0,"../atlas"); import atlas_measure as am
for f in sorted(glob.glob("../atlas/shapes/GRID-6x8-48-*.json"))+["breaker-cases/A-line-4x4-finite.json"]:
    s=json.load(open(f))
    if 'rays4' not in s: print(f,'no rays4'); continue
    R=np.array([[float(x) for x in r] for r in s['rays4']]); R/=np.linalg.norm(R,axis=1)[:,None]; M=[tuple(t) for t in s['members']]
    n=len(R); m=len(M); N=n+4*m+1
    A=lil_matrix((m*(n-3),N)); E=lil_matrix((3*m,N)); a=e=0
    for i,t in enumerate(M):
        for p in range(n):
            if p in t: E[e,p]=-1; E[e,n+4*i:n+4*i+4]=R[p]; e+=1
            else: A[a,p]=-1; A[a,n+4*i:n+4*i+4]=R[p]; A[a,N-1]=1; a+=1
    c=np.zeros(N); c[-1]=-1
    r=linprog(c,A_ub=A.tocsr(),b_ub=np.zeros(a),A_eq=E.tocsr(),b_eq=np.zeros(e),bounds=[(-1,1)]*n+[(None,None)]*(4*m)+[(None,1)],method='highs')
    mar=-r.fun if r.status==0 else None
    # smallest contradicting part, from the dual, FLOAT
    w=-r.ineqlin.marginals if r.status==0 else []
    sup=sorted({k//(n-3) for k in np.nonzero(np.abs(w)>1e-9)[0]}) if len(w) else []
    print(f.split("/")[-1],"margin %.3g"%mar,"part",len(sup),"exact test of the part (common heights?):",am.heights(s["rays4"],[M[i] for i in sup],40000) if len(sup)>2 else "-",flush=True)
