#!/usr/bin/env python3
"""Biquadratic final polynomial test (Bokowski / Richter-Gebert): a sign pattern chi on 4-subsets is NOT realisable by
real vectors if the system   log|t_big| > log|t_small|   over all 3-term Grassmann-Pluecker relations is infeasible.
(For each relation t1+t2+t3=0 with known signs, the term whose sign is alone is larger in absolute value than each of the others.)
  bfp.py model.json            model = list of [4-subset, +-1]   (or dict with key 'chi')
If infeasible, an exact rational Farkas certificate is extracted and verified.  Control: chirotopes of real maps must be feasible."""
import sys, json, itertools, numpy as np
from fractions import Fraction
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from renc import parity
def inequalities(V,chi):
    idx={S:k for k,S in enumerate(itertools.combinations(range(V),4))}
    def sg(t): return chi[tuple(sorted(t))]*parity(t)
    def ix(t): return idx[tuple(sorted(t))]
    rows=[]; bad=0
    for p,q in itertools.combinations(range(V),2):
        rest=[x for x in range(V) if x!=p and x!=q]
        for a,b,c,d in itertools.combinations(rest,4):
            T=[((p,q,a,b),(p,q,c,d),1),((p,q,a,c),(p,q,b,d),-1),((p,q,a,d),(p,q,b,c),1)]
            s=[sg(x)*sg(y)*e for x,y,e in T]
            if s[0]==s[1]==s[2]: bad+=1; continue
            k=[i for i in range(3) if s.count(s[i])==1][0]
            for i in range(3):
                if i!=k: rows.append((ix(T[k][0]),ix(T[k][1]),ix(T[i][0]),ix(T[i][1])))   # L[k0]+L[k1]-L[i0]-L[i1] >= 1
    return rows,len(idx),bad
def test(V,chi,verbose=True):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    rows,n,bad=inequalities(V,chi)
    if bad: return "violates Grassmann-Pluecker (%d relations)"%bad
    m=len(rows); r=np.repeat(np.arange(m),4); c=np.array(rows).ravel(); v=np.tile([1.,1.,-1.,-1.],m)
    A=coo_matrix((v,(r,c)),shape=(m,n)).tocsr()
    res=linprog(np.zeros(n),A_ub=-A,b_ub=-np.ones(m),bounds=[(None,None)]*n,method="highs")
    if res.status==0:
        L=res.x; assert np.min(A@L)>=1-1e-6
        return "LP feasible (no biquadratic final polynomial; says nothing about realisability)"
    # Farkas: y>=0, y^T A = 0, sum y = 1
    from scipy.sparse import vstack
    Aeq=vstack([A.T.tocsr(),coo_matrix(np.ones((1,m)))]).tocsr()
    res2=linprog(np.zeros(m),A_eq=Aeq,b_eq=np.concatenate([np.zeros(n),[1.0]]),bounds=[(0,None)]*m,method="highs")
    if res2.status!=0: return f"LP infeasible (status {res.status}) but no Farkas vector found (status {res2.status})"
    y=res2.x; sup=[i for i in range(m) if y[i]>1e-9]
    # exact: nullspace of the support columns
    import sympy as sp
    cols=sorted({c for i in sup for c in rows[i]}); cm={c:k for k,c in enumerate(cols)}
    M=sp.zeros(len(cols),len(sup))
    for j,i in enumerate(sup):
        for c,val in zip(rows[i],(1,1,-1,-1)): M[cm[c],j]+=val
    ns=M.nullspace(); ok=False; cert=None
    for comb in ns if len(ns)==1 else []:
        vec=[x for x in comb]; 
        if all(x>0 for x in vec) or all(x<0 for x in vec): ok=True; cert=[abs(x) for x in vec]
    if not ok and ns:
        # least squares onto the float y to pick a positive combination
        Bm=np.array(sp.Matrix.hstack(*ns).tolist(),float); co=np.linalg.lstsq(Bm,y[sup],rcond=None)[0]
        co=[sp.nsimplify(x,rational=True,tolerance=1e-9) for x in co]; vec=sum((c_*n_ for c_,n_ in zip(co,ns)),sp.zeros(len(sup),1))
        if all(x>0 for x in vec) and all(x==0 for x in (M*vec)): ok=True; cert=list(vec)
    if ok:
        return f"NOT REALISABLE: exact Farkas certificate, positive rational combination of {len(sup)} biquadratic inequalities sums to 0 > 0", [(rows[i],str(w)) for i,w in zip(sup,cert)]
    return f"LP infeasible (floating point, support {len(sup)}); exact certificate not extracted"
if __name__=="__main__":
    J=json.load(open(sys.argv[1])); L=J["chi"] if isinstance(J,dict) else J
    chi={tuple(k):v for k,v in L}; V=max(max(k) for k in chi)+1
    out=test(V,chi)
    if isinstance(out,tuple):
        print(sys.argv[1],":",out[0]); json.dump(out[1],open(sys.argv[1].split("/")[-1]+".farkas.json","w"))
    else: print(sys.argv[1],":",out)
