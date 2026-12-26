from shapes import *
from fractions import Fraction as Fr
import random
rng=random.Random(4)
for n in (6,8,10):
    X=[(t,t*t,t**3,t**4) for t in [i-n//2 for i in range(n)]] if 0 else None
    # curve (cos t, sin t, cos 2t, sin 2t): regular, all edges {i,i+1} have degree n-2
    import math
    K=10**7
    base=[tuple(round(K*f) for f in(math.cos(2*math.pi*i/n),math.sin(2*math.pi*i/n),math.cos(4*math.pi*i/n),math.sin(4*math.pi*i/n))) for i in range(n)]
    base=[tuple(c+rng.randint(-50,50) for c in v) for v in base]
    for lam in (0.02,0.005,.001,.0002):
        pts=list(base)
        for i in range(0,n,2):
            pts.append(tuple(round((a+b)/2*(1+lam)) for a,b in zip(base[i],base[i+1])))
        try: s=Shape(pts,[tuple(rng.randint(-99,99) for _ in range(4)) for _ in pts])
        except ValueError: continue
        V=s.V;M=V*(V-1)//2-len(s.edges)
        miss=[(a,b) for a in range(V) for b in range(a) if frozenset((a,b)) not in s.edges]
        if len(s.verts)<V or M!=n//2: continue
        Z=0;ts=[];deg4=0;tot=0
        for i in range(n//2):
            v=n+i;x,y=2*i,2*i+1
            t=sum(1 for T in C(range(V),4) if x in T and y in T and v in [w for B in s.B[T] if len(B)==1 for w in B]);ts.append(t)
            for a in range(V):
                if a not in(v,x,y): r=ring(s,v,a);tot+=1;deg4+=len(r)==4
        print('n',n,'V',V,'M',M,'missing are the edges',sorted(miss)==sorted((2*i+1,2*i) for i in range(n//2)),'t',ts,'V-3=',V-3,'Z',sum(ts),'V^2/3=',V*V/3,'stars v_i a of degree 4:',deg4,'of',tot,'lam',lam)
        break
    else: print('n',n,'no lam worked',M)
