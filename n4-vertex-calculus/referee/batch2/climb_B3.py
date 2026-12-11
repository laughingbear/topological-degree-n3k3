"""B3: per-edge count A_n(e) = sum over columns f of row e with facet {e,f} in W_n of s_{ef}; claim max = V-4 for V>=11 (4,5,7,9 at V=7,9,11,13).
Own climb over maps (and directions). usage: python3 -I climb_B3.py V seed steps"""
import sys, numpy as np, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import *
V,seed,steps=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); rng=np.random.default_rng(seed)
RS=RowStructure(V); ROWS=np.array(RS.ROWS)
def maxA(C, ndir=400, dirs=None):
    Nrm,FACE,PAT=face_data(C); s=signs(C)
    X=unit(rng.standard_normal((ndir,4))) if dirs is None else dirs
    W=W_from_signs(np.sign(X@Nrm.T).astype(np.int8),FACE,PAT)          # (ndir,F)
    A=(W[:,ROWS]*s[ROWS][None]).sum(2)                                   # (ndir,V)
    k=np.unravel_index(A.argmax(),A.shape); return A.max(), X[k[0]], k[1]
C=unit(rng.standard_normal((V,4))); cur,n,e=maxA(C); sig=0.4; t0=time.time()
for it in range(steps):
    C2=C.copy(); vs=rng.choice(V,rng.integers(1,4),replace=False); C2[vs]+=sig*rng.standard_normal((len(vs),4)); C2=unit(C2)
    try: v,n2,e2=maxA(C2)
    except np.linalg.LinAlgError: continue
    if v>=cur: C,cur,n,e=C2,v,n2,e2
    if it%100==99: sig=max(sig*0.9,0.03)
# refine the direction: descent around n with many samples
best=cur
for sc in (0.3,0.1,0.03,0.01):
    X=unit(n[None]+sc*rng.standard_normal((3000,4))); v,n2,e2=maxA(C,dirs=X)
    if v>=best: best,n,e=v,n2,e2
d=degree(C); q=int((signs(C)<0).sum())
print(f"B3 V={V} seed={seed}: max_e,n A_n(e) = {best} (claim V-4 = {V-4}; max possible V-3 = {V-3}); at edge {e}, deg={d}, q={q}; identity check sum_e A = {int((W_from_signs(np.sign(n@face_data(C)[0].T)[None].astype(np.int8),*face_data(C)[1:])[:,ROWS]*signs(C)[ROWS][None]).sum())} vs 4deg={4*d}; {time.time()-t0:.0f}s", flush=True)
