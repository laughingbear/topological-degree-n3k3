"""A1 numeric: 4 deg < F + (p_c - V)/2 + 3q/2 on random, perturbed-ThmC and package adversary maps; also the refuted old bound."""
import sys, glob, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import *
rng=np.random.default_rng(11); worst=1e9; n=0; viol=0; old_viol=0
def check(C):
    global worst,n,viol,old_viol
    V=len(C); s=signs(C); F=len(s); q=int((s<0).sum()); d=degree(C)
    cons=[k for k,t in enumerate(facets(V)) if len({(x-t[0])%V for x in t}&{0,1,2,3})==4 or len({(x-t[2])%V for x in t}&{0,1,2,3})==4]
    # consecutive-four facets: vertex set = {i,i+1,i+2,i+3} for some i
    cons=[k for k,t in enumerate(facets(V)) if any(set(t)=={(i+j)%V for j in range(4)} for i in range(V))]
    assert len(cons)==V
    pc=int((s[cons]>0).sum()); rhs=F+(pc-V)/2+1.5*q; slack=rhs-4*d; worst=min(worst,slack); n+=1
    if 4*d>=rhs: viol+=1
    if abs(d)>=(V*V-4*V)/8+3*q/8: old_viol+=1
for V in range(6,14):
    for r in range(40): check(unit(rng.standard_normal((V,4))))
for V in (9,11,13):
    check(unit(thmC(V)))
    for r in range(20): check(unit(thmC(V)+0.3*rng.standard_normal((V,4))*(rng.random((V,1))<0.4)))
for f in glob.glob('/home/claude/pkg/batch2-review-2026-12-10/code/p331/*.npy'):
    C=np.load(f)
    if C.ndim==2 and C.shape[1]==4 and len(C)<=21: check(unit(C))
print(f"{n} maps: violations of corrected A1: {viol}; min slack (rhs - 4deg) = {worst}; maps where the OLD bound deg < (V^2-4V)/8+3q/8 fails: {old_viol}")
