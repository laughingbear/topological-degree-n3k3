# Referee's own suggestion (step 5): adjacent pairs x = y+1.  Checks of the intermediate steps of the proposed argument.
#  (1) mirrored Lemma W: w_x = sum over fan triangles {x+1,j,j+1}, j=x+2..x-3, at direction ~ -C_{x-1} (mod C_x)
#  (2) for x=y+1: w_y(C^(x)) is the same fan (apex y-1) evaluated at +C_x instead of -C_x
#  (3) one-sided extremal maps (w_y(C) = w_y(C^(x)) = b): odd V - predicted impossible; even V - predicted complementary patterns
#      and -p_{y-1} in cone(p_j,p_{j+1}) for every slot, p = image in R^4/span(C_x,C_y), the p_j alternating sides of the line R p_{y-1}.
import numpy as np, collections, time, sys
from core import *
rng=np.random.default_rng(17); st=collections.Counter()
def fan(C,v,apex,d):
    """signs of the fan triangles {apex,j,j+1} (j=v+2..v-3) of the link of v covering direction d (mod C_v)"""
    V=len(C); E=Ev(C,u=d); F=E.F; out=[]
    for m in range(V-4):
        j=(v+2+m)%V; G={apex,v,j,(j+1)%V}; a=[k for k in range(len(F)) if set(int(g) for g in F[k])==G][0]
        cov=all(E.pos[a][c] or F[a][c]==v for c in range(4)); out.append('.' if not cov else '+' if E.sg[a]>0 else '-')
    return ''.join(out)
val=lambda p: p.count('+')-p.count('-')
for V in range(6,12):
    for it in range(200):
        C=rng.standard_normal((V,4)); C/=np.linalg.norm(C,axis=1)[:,None]; x=int(rng.integers(V)); y=(x-1)%V
        E=Ev(C,rng=rng); Cx=C.copy(); Cx[x]*=-1
        st['(1) tested']+=1; st['(1) mirrored fan sum == w_x']+= val(fan(C,x,(x+1)%V,-C[y]+1e-6*rng.standard_normal(4)))==E.w([x])
        st['(2) fan(apex y-1) at +C_x == w_y(C^(x))']+= val(fan(C,y,(y-1)%V,C[x]+1e-6*rng.standard_normal(4)))==Ev(Cx,rng=rng).w([y])
        st['(2) fan(apex y-1) at -C_x == w_y(C)']+= val(fan(C,y,(y-1)%V,-C[x]+1e-6*rng.standard_normal(4)))==E.w([y])
# (3) climb T = w_y(C) + w_y(C^(x)) = 2 w_y - w_xy for the adjacent pair (y,x) = (0,1)
def T(C,u):
    E=Ev(C,u=u)
    if E.minlam<1e-9: return None
    return 2*E.w([0])-E.w([0,1])
for V in (6,7,8,9,10,11,12):
    b=bof(V); t0=time.time(); best=collections.Counter(); ex=[]
    while time.time()-t0<25:
        C=rng.standard_normal((V,4)); u=rng.standard_normal(4); cur=T(C,u)
        if cur is None: continue
        for i in range(2500):
            Q=C.copy(); k=rng.integers(V); Q[k]+=10**rng.uniform(-3,0)*np.linalg.norm(C[k])*rng.standard_normal(4); s=T(Q,u)
            if s is not None and s>=cur: C,cur=Q,s
            if cur>=2*b: break
        best[cur]+=1
        if cur>=2*b: ex.append(C/np.linalg.norm(C,axis=1)[:,None])
    print(f"V={V} b={b}: best w_y(C)+w_y(C^(y+1)) over restarts: {dict(sorted(best.items()))}  (2b={2*b}); one-sided extremal examples: {len(ex)}")
    for C in ex:
        y,x=0,1; p1=fan(C,y,V-1,-C[x]+1e-7*rng.standard_normal(4)); p2=fan(C,y,V-1,C[x]+1e-7*rng.standard_normal(4))
        comp=all((a=='+')!=(c=='+') for a,c in zip(p1,p2)) and '-' not in p1+p2
        st[f'(3) V={V}: patterns at -C_x / +C_x complementary (every slot covered exactly once, all +): {comp}']+=1
        # plane R^4/span(C_x,C_y)
        B=np.linalg.svd(C[[x,y]])[2][2:]; p=C@B.T; r=-p[(y-1)%V]
        det=lambda a,c:a[0]*c[1]-a[1]*c[0]
        inc=all(det(p[(y+2+m)%V],r)*det(p[(y+2+m)%V],p[(y+3+m)%V])>0 and det(r,p[(y+3+m)%V])*det(p[(y+2+m)%V],p[(y+3+m)%V])>0 for m in range(V-4))
        sides=[int(np.sign(det(r,p[(y+2+m)%V]))) for m in range(V-3)]
        st[f'(3) V={V}: -p_(y-1) in cone(p_j,p_j+1) for all slots: {inc}; sides alternate: {all(sides[i]!=sides[i+1] for i in range(len(sides)-1))}; p_(y+2), p_(y-2) same side: {sides[0]==sides[-1]}']+=1
for k,v in sorted(st.items()): print(f"{v:6d}  {k}")
