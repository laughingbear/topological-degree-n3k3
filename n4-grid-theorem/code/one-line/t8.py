import random,time,itertools
from circ import *
random.seed(21); t0=time.time()
def rv():
    r=random.random()
    if r<.4: return F(random.randint(1,30),random.choice((1,7)))
    return F(random.choice((2,10)))**random.randint(-5,7)*random.randint(1,5)
def m(pos,j,k,u): tt,b,be,c,ga=pos; return (b[j]-c[k]*u)/(be[j]+ga[k])
def pair_dir(a,b_,pos,zero=None,sign=None):
    """is there a direction for pair a->b_ with extra strict inequality vec.d>0 ?"""
    cols,d=nf_rows([a,b_],pos,[(0,1,(1,0))]); cols=cols+[(tuple(sign),1)]
    return not farkas(cols,4)
res=dict(pairs=0,order_bad=0,zeta_bad=0,J=0,Jbad=0,free=0,free_ab=0,free_ab_bad=0,free_not=0,free_not_circle=0,a_fail_c=0,b_fail_c=0,mix=0)
while time.time()-t0<100:
    t3,t=sorted((rv(),rv()))
    b=[rv() for _ in range(2)]; c=[rv() for _ in range(3)]; be=[rv() for _ in range(2)]; ga=[rv() for _ in range(3)]
    if t3==t or any(len(set(z))<len(z) for z in (b,c,be,ga)): continue
    pos=([t3,t],b,be,c,ga); T1,T2,T3=(1,0,0),(1,1,1),(0,0,2)
    for p,q in ((T1,T2),(T3,T1),(T3,T2)):
        if random.random()<.3 and not crossing_nf(p,q,pos):
            res['pairs']+=1
            key=lambda T:(pos[0][T[0]],m(pos,T[1],T[2],pos[0][T[0]]))
            if key(p)>key(q): p,q=q,p
            if pair_dir(p,q,pos,sign=(-1,0,0,0)): res['order_bad']+=1
            if pair_dir(p,q,pos,sign=(0,0,-1,0)): res['zeta_bad']+=1
    if not(m(pos,1,1,t)<m(pos,0,0,t) and be[0]>be[1]): continue
    A=[m(pos,0,1,u)<=m(pos,0,2,u) for u in (t3,t)]; Bb=m(pos,0,2,t)<=m(pos,1,2,t)
    q=circle_nf([T3,T2,T1],pos)
    if all(A) and Bb:
        res['J']+=1; res['Jbad']+=not q
    if not any(crossing_nf(p,r,pos) for p,r in ((T1,T2),(T3,T1),(T3,T2))):
        res['free']+=1
        if all(A) and Bb: res['free_ab']+=1; res['free_ab_bad']+=not q
        else:
            res['free_not']+=1; res['free_not_circle']+=q
            if q and not Bb: res['b_fail_c']+=1
            elif q: res['mix' if any(A) else 'a_fail_c']+=1
print(res)
