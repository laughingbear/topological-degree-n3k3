# B490 own exact program. Hub curve g_x(y) = max over (p,q) of zero of p+t q-w on height y (convex, piecewise linear), all heights.
import random,sys,time
from fractions import Fraction as F
def curve(P,Q,h):
    t,w=h;L={}
    for i,p in enumerate(P):
        for j,q in enumerate(Q):
            a,b,c=(p[r]+t*q[r]-w[r] for r in range(3)); assert a>0,'DIR'
            s,k=-b/a,-c/a
            if s not in L or k>L[s][0]: L[s]=(k,i,j)
    H=[]                                   # upper envelope of lines s*y+k, slopes rising
    for s in sorted(L):
        k,i,j=L[s]
        while H:
            y=(H[-1][1]-k)/(s-H[-1][0])
            if len(H)>1 and y<=H[-1][4]: H.pop()
            else: break
        H.append((s,k,i,j,y if H else None))
    return H                               # (slope, const, p, q, start height)
def at(H,y):
    r=H[0]
    for z in H[1:]:
        if z[4]<=y: r=z
    return r[0]*y+r[1]
def pieces(Hs):                            # common subdivision; every curve is linear on each piece
    B=sorted({z[4] for H in Hs for z in H[1:]})
    B=[(B[0]-1 if B else F(0))]+B+[(B[-1]+1 if B else F(1))]
    return B
def signs(H1,H2):                          # exact sign sequence of g1-g2 over all heights, zeros left out, repeats merged
    B=pieces([H1,H2]);V=[at(H1,y)-at(H2,y) for y in B]
    lo=H1[0][0]-H2[0][0];hi=H1[-1][0]-H2[-1][0]      # behaviour at -inf, +inf
    S=[(-lo if lo else V[0])]+V+[(hi if hi else V[-1])]
    o=[]
    for v in S:
        if v and (not o or o[-1]!=(v>0)): o.append(v>0)
    return o                               # linear between nodes, so nothing is missed
def arcs(Hs):
    B=pieces(Hs);big=10**7;B=[B[0]-big]+B+[B[-1]+big];seq=[]
    for a,b in zip(B,B[1:]):
        va=[at(H,a) for H in Hs];vb=[at(H,b) for H in Hs]
        y=F(0);k=min(range(len(Hs)),key=lambda i:(va[i],vb[i]-va[i]))
        while 1:
            if not seq or seq[-1]!=k: seq.append(k)
            best=None
            for i in range(len(Hs)):
                d=(vb[k]-va[k])-(vb[i]-va[i])
                if d>0:
                    z=(va[i]-va[k])/d
                    if z<1 and (best is None or (z,-d)<best[:2]): best=(z,-d,i)
            if best is None: break
            assert best[0]>=y; y=best[0]; k=best[2]
    return seq
if sys.argv[1]=='ex':
    for k,m in ((4,4),(8,8),(12,12),(6,9)):
        P=[(F(1),F(-2*j),F(j*j)) for j in range(-k,k+1) if j%2==0];Q=[(F(1),F(-2*j),F(j*j)) for j in range(-k,k+1) if j%2]
        X=[]
        for i in range(m):
            s=F(2*i-m+1,2*m);X.append(((1-s/2)/(1+s/2),(F(0),F(0),s*s/4/(1+s/2))))
        S=arcs([curve(P,Q,x) for x in X])
        print((len(P),len(Q),m),'arcs',len(S),'formula',2*k*(m-1)+1,'min e.N',min(p[0]+t*q[0]-w[0] for p in P for q in Q for t,w in X),'min t',min(t for t,_ in X))
else:
    rng=random.Random(int(sys.argv[2]));T=time.time();from collections import Counter;C=Counter();mx=0
    while time.time()-T<float(sys.argv[3]):
        D=rng.choice([2,3,1000]);R=lambda s:F(rng.randint(-s*D,s*D),D)      # D=2,3: many ties and tangencies
        n=rng.randint(2,7);nx=rng.randint(2,6);mode=rng.randint(0,2)
        if mode==0: # near signs (+)
            P=[(1+abs(R(2)),abs(R(3))+1,R(3)) for _ in range(n)];Q=[(1+abs(R(2)),-abs(R(3))-1,R(3)) for _ in range(n)];g=rng.choice([0,0,1]);W=lambda:(R(1)*g/2,R(1)*g/2,R(2))
        else:       # tangent planes of paraboloids, no signs
            e=8*rng.choice([1,2])
            def tan():
                a,b=R(1)/2,R(2);return (e-2*a,-2*b,a*a+b*b)
            P=[tan() for _ in range(n)];Q=[tan() for _ in range(n)];g=rng.choice([0,1]);W=lambda:(R(1)*g,R(1)*g,R(1)/2)
        X=[(F(rng.randint(1,12),4),W()) for _ in range(nx)]
        H=[curve(P,Q,x) for x in X];C['configs']+=1;allok=True
        N=lambda p,q,x:tuple(p[r]+x[0]*q[r]-x[1][r] for r in (0,1))
        for i in range(nx):
            for j in range(i):
                x,y=X[i],X[j]
                ds=[u[0]*v[1]-u[1]*v[0] for p in P for q in Q for u,v in [(N(p,q,x),N(p,q,y))]]
                S=signs(H[i],H[j]);ch=len(S)-1
                strict=all(d>0 for d in ds) or all(d<0 for d in ds);weak=all(d>=0 for d in ds) or all(d<=0 for d in ds)
                if weak:
                    C['DET strict' if strict else 'DET weak']+=1
                    assert ch<=1,'LEMMA B FAILS'
                    if ch==1:
                        C['DET with a crossing']+=1
                        assert S==([False,True] if max(ds)>0 else [True,False]),'SIGN RULE FAILS'   # det(Nx,Ny)>0: y west above
                else:
                    allok=False;C['control: DET fails']+=1;C['control: DET fails, crossings>=2']+=ch>=2;mx=max(mx,ch)
        a=len(arcs(H))
        if allok: C['all pairs DET']+=1;assert a<=nx,'ARCS'
        else: C['control: arcs>|X|']+=a>nx
    print(dict(C),'most crossings of one pair in control',mx)
