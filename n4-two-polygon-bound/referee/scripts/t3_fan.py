"""Exhaustive exact test: triangle lemma |T^T M c'| <= floor(L'/2) (T any triangle, c' any simple cycle, sharing allowed),
fan bound |c^T M c'| <= min((L-2)floor(L'/2),(L'-2)floor(L/2)), and (b) c^T M c' <= L L'/4 for all pairs with L,L'<=6."""
import os, time; os.nice(19)
from core import *
def run(name,P,Lmax):
    t0=time.time(); n=len(P); u=randu(P,seed=11); M=build_M(P,u)
    cyc=simple_cycles(n,Lmax); Z=np.array([cyc_vec(n,c) for c in cyc]); Ls=np.array([len(c) for c in cyc])
    G=Z@M@Z.T   # all pairs (exact ints)
    tri=Ls==3
    T=G[tri]; viol_tri=np.sum(np.abs(T)>Ls[None,:]//2)
    tri_tight=np.sum(np.abs(T)==Ls[None,:]//2)
    Lr=Ls[:,None]; Lc=Ls[None,:]
    fan=np.minimum((Lr-2)*(Lc//2),(Lc-2)*(Lr//2))
    viol_fan=np.sum(np.abs(G)>fan)
    Gq=4*G-Lr*Lc  # (b) violated iff >0
    small=(np.minimum(Lr,Lc)<=4)|((Lr==5)&(Lc==5))
    viol_b_small=np.sum((Gq>0)&small); viol_b_any=np.sum(Gq>0)
    best={}
    for L in range(3,Lmax+1):
        for L2 in range(L,Lmax+1):
            sub=G[np.ix_(Ls==L,Ls==L2)]; best[(L,L2)]=int(sub.max())
    diag=np.diag(G); dmax={L:int(diag[Ls==L].max()) for L in range(3,Lmax+1)}
    print(f"{name}: cycles={len(cyc)} pairs={G.size} tri-lemma viol={viol_tri} (tight cases {tri_tight}) fan viol={viol_fan} "
          f"(b)viol small={viol_b_small} (b)viol any={viol_b_any} secs={time.time()-t0:.0f}")
    print("   max c^T M c' by (L,L'):",best); print("   max 2deg(c) by L:",dmax)
for s in range(3): run(f"rand8-s{s}",randpts(8,seed=200+s),6)
run("alt8",alt(8),6)
run("alt9-L<=6",alt(9),6)
run("rand9-L<=6",randpts(9,seed=77),6)
