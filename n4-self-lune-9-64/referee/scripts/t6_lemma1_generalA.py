import random
from core import *; from selfq import *
rng=random.Random(606); n=0; flipsign=set()
def single_lune(P,A,k):
    V=len(P); bm,b0,bp=P[k-1],P[k],P[(k+1)%V]; sp=sm=0; cnt=0
    for (a0,a1) in A:
        d0,d1=det4(bm,b0,bp,a0),det4(bm,b0,bp,a1)
        if d0==0 or d1==0: raise Degenerate
        if sg(d0)==sg(d1): continue
        cnt+=1; r=ker5([a0,a1,bm,b0,bp]); s0=sg(r[0])
        if sg(r[2])==-s0 and sg(r[4])==-s0: sp+=sg(d1)
        elif sg(r[2])==s0 and sg(r[4])==s0: sm+=sg(d1)
    return sp,sm,cnt
while n<200:
    V=rng.randint(5,10); P=[rand_vec(rng,1000) for _ in range(V)]
    A=poly_edges([rand_vec(rng,1000) for _ in range(rng.randint(3,9))])
    try:
        G=poly_edges(P); aG=poly_edges([neg(p) for p in P]); Gt=tilde_edges(P)
        lG,laG,lGt=lk_fan(A,G),lk_fan(A,aG),lk_fan(A,Gt)
        Sp,Sm,cnt=lune_sums(P,A)
        circ=[lk_fan(A,circle_edges(P,j)) for j in range(V)]
        k=rng.randrange(V); Pf=list(P); Pf[k]=neg(P[k])
        lGf=lk_fan(A,poly_edges(Pf)); spk,smk,_=single_lune(P,A,k)
    except Degenerate: continue
    n+=1
    assert Sp==2*lG-lGt and Sm==lGt-2*laG, "consequence"
    assert sum(circ)==lG+laG-lGt, "circle"
    assert all(2*abs(c)<=m for c,m in zip(circ,cnt)), "circle bound"
    flipsign.add((lGf-lG, spk) if spk else None)
fs={t for t in flipsign if t}
print("general A tests",n,"all Lemma-1 consequences exact; flip: (lk change, I(A,S_k^+)) pairs seen:",sorted(fs))
