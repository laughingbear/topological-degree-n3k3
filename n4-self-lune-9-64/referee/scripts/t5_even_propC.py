import random, sys
from core import *; from selfq import *
rng=random.Random(55)
# Theorem B (V even): x <= V^2/4 + min(x',y') + O(V);  |x - x'| <= V^2/4 + O(V)
worst=dict(B1=-1e9,B2=-1e9,B0=-1e9); n=0
while n<150:
    V=rng.choice([6,8,10,12]); P=[rand_vec(rng,1000) for _ in range(V)]
    Pp=[p if k%2==0 else neg(p) for k,p in enumerate(P)]
    try:
        x=lk_fan(poly_edges(P),poly_edges([neg(p) for p in P]))
        xp=lk_fan(poly_edges(Pp),poly_edges([neg(p) for p in Pp]))
        yp=lk_fan(poly_edges(perturb(Pp,rng)),poly_edges(Pp))
        R=analyse(P,rng,do_types=False)
    except Degenerate: continue
    n+=1; s=1 if x>=0 else -1
    worst['B1']=max(worst['B1'], s*x-V*V/4-min(s*xp,s*yp))
    worst['B2']=max(worst['B2'], abs(x-xp)-V*V/4)
    worst['B0']=max(worst['B0'], s*x-V*V/4-s*R['wt']/4)
print("Theorem B random V even (max slack):",worst)
# Prop C: vertices mostly in upper half-space x4>0, a few below; sphere Sigma = {x4=0}
viol=0; tight=-1e9; m=0
while m<300:
    V=rng.randint(6,13); P=[]
    nl=rng.randint(0,V//2)
    for k in range(V):
        v=list(rand_vec(rng,1000)); v[3]=abs(v[3])+1
        P.append(tuple(v))
    idx=rng.sample(range(V),nl)
    for k in idx: P[k]=P[k][:3]+(-P[k][3],)
    try: x=lk_fan(poly_edges(P),poly_edges([neg(p) for p in P]))
    except Degenerate: continue
    m+=1
    up=[p[3]>0 for p in P]
    s=sum(up[k]!=up[(k+1)%V] for k in range(V))
    nU=sum(up[k] and up[(k+1)%V] for k in range(V)); nL=V-s-nU
    elig=0
    typ=['U' if up[k] and up[(k+1)%V] else 'L' if (not up[k] and not up[(k+1)%V]) else 'X' for k in range(V)]
    for i in range(V):
        for j in range(i+2,V):
            if (j+1)%V==i: continue
            t={typ[i],typ[j]}
            if t=={'U','L'} or ('X' in t): elig+=1
    if abs(x)>elig: viol+=1; print("PropC count violated",V,x,elig)
    bound=V*V/4+s*V/2-s*s/4
    if abs(x)>bound: viol+=1
    tight=max(tight,abs(x)-elig)
print("Prop C: tests",m,"violations",viol,"max |x|-eligible pairs",tight)
