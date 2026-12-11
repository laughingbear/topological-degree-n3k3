"""C4: precise hypothesis (H): every row has an offset in which every adjacent pair's 5-set {a,b,c_k,c_k+1,c_k+2} lies in a closed
half-space (no positive circuit). Under (H), E_e = 0 for all rows and deg <= F/4 + [V even]V/8 exactly. Test on Theorem C,
equivariant maps and perturbations; also the mu+mu' values of the good-offset pairs (are the cones complementary?)."""
import sys, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import *; from mc import MC
def unanimous(P):
    dep = np.array([(-1)**m*np.linalg.det(np.delete(P, m, axis=0)) for m in range(5)]); return (dep>0).all() or (dep<0).all()
def H_holds(C):
    V=len(C); bad_rows=0; details=[]
    for i in range(V):
        cols=[(i+2+k)%V for k in range(V-2)]   # path points c_0..c_{V-3}
        ok_off=[]
        for off in (0,1):
            pairs=range(off, V-4, 2)
            ok_off.append(all(not unanimous(C[[i,(i+1)%V,cols[k],cols[k+1],cols[k+2]]]) for k in pairs))
        if not any(ok_off): bad_rows+=1
        details.append(ok_off)
    return bad_rows, details
rng=np.random.default_rng(1)
for V in (9,11,13,15,21):
    C=unit(thmC(V)); b,d=H_holds(C); mc=MC(V,100000,seed=2); mu,s=mc.measures(C)
    # mu+mu' for pairs in the good offset of row 0
    i=0; cols=[(i+2+k)%V for k in range(V-2)]; off=[o for o in (0,1) if d[0][o]][0]
    vals=[mu[mc.fi[frozenset((0,1,cols[k],cols[k+1]))]]+mu[mc.fi[frozenset((0,1,cols[k+1],cols[k+2]))]] for k in range(off,V-4,2)]
    print(f"ThmC V={V}: rows violating (H): {b}; good offset per row {[ [o for o in (0,1) if dd[o]] for dd in d][:4]}...; row-0 good-offset pair sums mu+mu' = {np.round(vals,3).tolist()}")
# perturbations of Theorem C
for V in (9,13):
    for eps in (0.05,0.1,0.2,0.3):
        cnt=0
        for r in range(10):
            C=unit(thmC(V)+eps*rng.standard_normal((V,4))); b,_=H_holds(C); cnt+= (b==0)
        print(f"ThmC V={V} perturbed by {eps}: (H) holds in {cnt}/10 trials")
# random maps
for V in (9,13):
    cnt=0
    for r in range(20):
        C=unit(rng.standard_normal((V,4))); b,_=H_holds(C); cnt+=(b==0)
    print(f"random V={V}: (H) holds in {cnt}/20")
print("--- equivariant polygons C_i = R^i C_0, R = rotation by (2 pi k/V, 2 pi l/V) in two coordinate planes, C_0 = (1,0,1,0)/sqrt2 ---")
def equiv(V,k,l):
    th=2*np.pi*np.arange(V)*k/V; ph=2*np.pi*np.arange(V)*l/V
    return unit(np.column_stack([np.cos(th),np.sin(th),np.cos(ph),np.sin(ph)]))
for V in (11,13):
    res=[]
    for k in range(1,V):
        for l in range(k+1,V):
            C=equiv(V,k,l)
            try: d=degree(C)
            except Exception: continue
            s=signs(C)
            if (s==0).any(): continue
            b,_=H_holds(C); mc=MC(V,20000,seed=3); mu,ss=mc.measures(C)
            # total excess with best offset per row
            tot=0
            for i in range(V):
                cols=[(i+2+k2)%V for k2 in range(V-2)]
                ex=lambda kk: 0 if ss[mc.fi[frozenset((i,(i+1)%V,cols[kk],cols[kk+1]))]]!=ss[mc.fi[frozenset((i,(i+1)%V,cols[kk+1],cols[kk+2]))]] else max(0,mu[mc.fi[frozenset((i,(i+1)%V,cols[kk],cols[kk+1]))]]+mu[mc.fi[frozenset((i,(i+1)%V,cols[kk+1],cols[kk+2]))]]-0.5)
                tot+=min(sum(ex(kk) for kk in range(off,V-4,2)) for off in (0,1))
            res.append((k,l,d,int((s<0).sum()),b,round(tot,3)))
    print(f"V={V}: (k,l,deg,q,rows violating H, sum E_e):", res)
