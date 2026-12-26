import random,math
from fractions import Fraction as Fr
rng=random.Random(3); cnt=0
for it in range(300):
    n=rng.randint(8,60); ang=rng.sample(range(10**6),2*n)      # angle in [0,1) times pi, scaled 10^6
    if rng.random()<.3: ang=sorted(ang)
    sg=[rng.choice((0,1)) for _ in ang]; Pn,Qn=list(range(n)),list(range(n,2*n))
    d=rng.choice([.5,.7,1]); G=[(p,q) for p in Pn for q in Qn if rng.random()<d]; eps=min(Fr(1),Fr(len(G),n*n))
    if n<4/eps: continue
    M=math.ceil(8/eps); size=math.ceil(Fr(2*n,M)); rk={c:i for i,c in enumerate(sorted(range(2*n),key=lambda c:ang[c]))}
    cl=lambda c:rk[c]//size; box={}
    for p,q in G:
        if cl(p)!=cl(q): box.setdefault((cl(p),sg[p],cl(q),sg[q]),[]).append((p,q))
    B=max(box.values(),key=len); assert len(B)*648>=eps**3*n*n
    for b in box.values():
        P1={p for p,q in b}; Q1={q for p,q in b}; full=lambda c:ang[c]+10**6*sg[c]
        A=sorted((full(c),c in Q1) for c in P1|Q1)
        # some rotation: spread < pi and sides not mixed
        ok=False
        for k in range(len(A)):
            r=A[k:]+[(a+2*10**6,s) for a,s in A[:k]]
            if r[-1][0]-r[0][0]<10**6 and sum(r[i][1]!=r[i+1][1] for i in range(len(r)-1))==1: ok=True
        assert ok
    cnt+=1
print('Lemma 2: tested',cnt)
