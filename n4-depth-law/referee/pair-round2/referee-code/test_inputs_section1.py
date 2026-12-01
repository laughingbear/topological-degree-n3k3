# (1) sanity of the assumed inputs (W, A1 on links, A2, Prop. A corrected, slot-wise), with emphasis on distance 1 and 2
# (2) D1 section 1 (the zigzag) on every configuration I could make that satisfies its hypotheses
import numpy as np, collections, sys
from lib import *
rng=np.random.default_rng(2026); R=collections.Counter()

def fan_pattern(C,V,y,dirsign=+1,apex=-1,eps=1e-7,g=None):
    """4-space pattern at y. apex=-1: apex y-1, direction -C_{y+1} (mod C_y), slots j=y+2..y-3.
       apex=+1 (mirrored): apex y+1, direction -C_{y-1}, same slots.  dirsign=-1 uses the opposite direction."""
    if g is None: g=rng.standard_normal(4)
    d=dirsign*(-C[(y-apex)%V]+eps*g); pat=[]
    for j in slots(y,V):
        G=[(y+apex)%V,y,j,(j+1)%V]
        # orientation: sign of det in the facet order (i,i+1,j,j+1)
        order=[(y-1)%V,y,j,(j+1)%V] if apex==-1 else [y,(y+1)%V,j,(j+1)%V]
        s=np.sign(np.linalg.det(C[order])); L=np.linalg.solve(C[G].T,d)
        pat.append(int(s) if (L[0]>0 and L[2]>0 and L[3]>0) else 0)
    return pat

# ---- (1a) random maps: Lemma W, A1 on links, fan sum = w_y (both apexes), other triangles do not cover
for V in range(5,12):
    F=facets(V); b=(V-3)//2
    for rep in range(150):
        C=rng.standard_normal((V,4)); u=rng.standard_normal(4); u2=rng.standard_normal(4)
        w=[wT(C,F,u,[v]) for v in range(V)]; R['maps']+=1
        R['W: |w_v|<=b violated']+= any(abs(t)>b for t in w)
        R['w independent of u violated']+= w!=[wT(C,F,u2,[v]) for v in range(V)]
        y=int(rng.integers(V))
        R['fan sum (apex y-1, dir -C_{y+1}) != w_y']+= sum(fan_pattern(C,V,y))!=w[y]
        R['mirrored fan sum (apex y+1, dir -C_{y-1}) != w_y']+= sum(fan_pattern(C,V,y,apex=+1))!=w[y]
        for dd in (1,2,-1,-2):
            x=(y+dd)%V; Cx=neg(C,[x]); wxy=wT(C,F,u,[x,y])
            R['A1 link: w_y(C^(x)) != w_y - w_xy  (d=%d)'%abs(dd)]+= wT(Cx,F,u,[y])!=w[y]-wxy
            R['A1 link tests']+=1
        # adjacent x=y+1: the fan cones are the same and the direction flips (D2 claim)
        x=(y+1)%V; Cx=neg(C,[x]); g=rng.standard_normal(4)
        R['D2: fan(C^(x)) at +C_x != w_y(C^(x))']+= sum(fan_pattern(C,V,y,dirsign=-1,g=g))!=wT(Cx,F,u,[y])
        R['D2: fan pattern of C^(x) computed from C^(x) != pattern of C at opposite direction']+= fan_pattern(Cx,V,y,g=-g)!=fan_pattern(C,V,y,dirsign=-1,g=g)
        # mirrored at x with y negated
        Cy=neg(C,[y]); R['D2: mirrored fan at x at +C_y != w_x(C^(y))']+= sum(fan_pattern(C,V,x,dirsign=-1,apex=+1,g=g))!=wT(Cy,F,u,[x])
        R['D2: mirrored fan at x at -C_y != w_x(C)']+= sum(fan_pattern(C,V,x,apex=+1,g=g))!=w[x]
# ---- (1b) point configurations: A2 and Proposition A (corrected lift), slot by slot, distance 2 (and 3, 4 as control)
for V in (6,7,8,9,10,12):
    F=facets(V)
    for rep in range(200):
        P=rng.standard_normal((V,3)); y=int(rng.integers(V)); dd=int(rng.choice([2,-2,3,4])); x=(y+dd)%V
        if x in ((y+1)%V,(y-1)%V): continue
        C=lift(P,x,y); u=rng.standard_normal(4); R['point configs']+=1
        S=wT(C,F,u,[x])+wT(C,F,u,[y])-wT(C,F,u,[x,y]); R['A2: deg != S on half-space pair']+= deg(C,F,u)!=S
        Zs=P.copy(); Zs[x]=2*P[y]-P[x]
        o1,p1=omega(Zs,y,V,True); o2,p2=omega(P,y,V,True)
        R['PropA: w_y(C) != omega_y(Z^X*)']+= wT(C,F,u,[y])!=o1
        R['PropA: w_y(C^(x)) != omega_y(Z)']+= wT(neg(C,[x]),F,u,[y])!=o2
        R['PropA slotwise: fan pattern of C != crossing pattern of Z^X*']+= fan_pattern(C,V,y)!=p1
        R['PropA slotwise: fan pattern of C^(x) != crossing pattern of Z']+= fan_pattern(neg(C,[x]),V,y)!=p2
        R['PropA nonzero counts seen']+= (o1!=0)+(o2!=0)

# ---- (2) section 1 on examples
def kpattern(V,k):
    b=(V-4)//2; return [1 if (m%2==1 and m<=2*k-1) or (m%2==0 and m>=2*k+2) else 0 for m in range(1,2*b+1)]
for fn,side in (('out/hits_O.txt','y'),('out/hits_X.txt','x')):
    for h in read_hits(fn):
        V=int(h['head']['V']); b=(V-4)//2; y,x=0,2; C=h['C']; P=-C[:, :3]*0
        P=C[:,:3]/C[:,3:4]                                   # C_k=(P_k,1), C_x=(-X,-1): P = first three / last in every case
        v,o=(y,x) if side=='y' else (x,y)
        Zs=P.copy(); Zs[o]=2*P[v]-P[o]
        w1,p1=omega(Zs,v,V,True); w2,p2=omega(P,v,V,True); R['one-sided examples at '+side]+=1
        assert w1==b and w2==b
        want=kpattern(V,0) if side=='y' else kpattern(V,b)
        R['sec.1 at %s: pattern != predicted (k=%s) in Z or Z*'%(side,'0' if side=='y' else 'b')]+= (p1!=want)+(p2!=want)
        R['sec.1 at %s: 4-space fan patterns != predicted'%side]+= (fan_pattern(C,V,v)!=want)+(fan_pattern(neg(C,[o]),V,v)!=want)
        # sides of the Q_i
        Q=[P[(x+i)%V] for i in range(1,2*b+2)]
        Pv=P[v]; n=np.cross(P[(v-1)%V]-Pv,P[(v+1)%V]-Pv); sd=[np.sign(n@(q-Pv)) for q in Q]
        if side=='y': ok=all(sd[i-1]==(-1 if i%2 else 1) for i in range(1,2*b+1))
        else: ok=all(sd[i-1]==(1 if i%2 else -1) for i in range(2,2*b+2))
        R['sec.1 at %s: sides of Q_i wrong'%side]+= not ok
import os
if os.path.exists('out/hits_A_d2.txt'):
    for h in read_hits('out/hits_A_d2.txt',cap=600):
        V=int(h['head']['V']); b=(V-4)//2; y,x=0,2; C=h['C']; R['(b,b,0) maps in 4-space, d=2 (no half-space), V=%d'%V]+=1
        bad=(fan_pattern(C,V,y)!=kpattern(V,0))+(fan_pattern(neg(C,[x]),V,y)!=kpattern(V,0))+(fan_pattern(C,V,x)!=kpattern(V,b))+(fan_pattern(neg(C,[y]),V,x)!=kpattern(V,b))
        R['sec.1 on (b,b,0) maps: some pattern != (k=0 at y, k=b at x)']+= bad>0
for k,v in sorted(R.items()): print('%7d  %s'%(v,k))
