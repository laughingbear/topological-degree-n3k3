# explicit exact lk = n-1 examples for (4,n), n=3..10, following Fable's recipe (planar B then tiny z-perturbation to make B simple)
import sys, math, json; sys.path.insert(0,'.')
from lk import *
from fractions import Fraction as F
def quadA(xs):
    # heights +1,-1,+1,-1 at v1..v4; edge v_i v_{i+1} crosses z=0 at midpoint x_i ; need x1-x2+x3-x4=0
    assert all(xs[0][k]-xs[1][k]+xs[2][k]-xs[3][k]==0 for k in range(2))
    p=[None]*4; p[0]=(F(3,7),F(5,11))
    for i in range(3): p[i+1]=tuple(2*xs[i][k]-p[i][k] for k in range(2))
    assert all(2*xs[3][k]-p[3][k]==p[0][k] for k in range(2))
    h=[1,-1,1,-1]
    return [(p[i][0],p[i][1],F(h[i])) for i in range(4)]
def winding(B,pt):
    # exact winding of planar closed polygon B (xy) around pt via crossing of rightward ray
    w=0
    for j in range(len(B)):
        a,b=B[j],B[(j+1)%len(B)]
        ya,yb=a[1]-pt[1],b[1]-pt[1]
        if (ya>0)!=(yb>0):
            assert ya!=0 and yb!=0
            x=a[0]+(b[0]-a[0])*(-ya)/(yb-ya)
            if x>pt[0]: w+= 1 if yb>ya else -1
    return w
out={}
eps=F(1,10**4)
for n in range(3,11):
    if n%2==1:
        k=(n-1)//2
        # star {n/k}: vertices on circle, rational approx
        V=[]
        for j in range(n):
            ang=2*math.pi*j*k/n
            V.append((F(round(1000*math.cos(ang+0.1)),1000),F(round(1000*math.sin(ang+0.1)),1000)))
        d=F(1,100)
        xs=[(F(0),d),(F(3),F(0)),(F(0),-d),(F(-3),F(0))]
    else:
        k=n//2
        # zigzag: crossing order d1,u1,...,dk,uk ; d_i in (0,1), u_i in (-1,0) for i<k, uk>1
        ds=[F(1,2)+F(i,4*k) for i in range(k)]
        us=[F(-1,2)-F(i,4*k) for i in range(k-1)]
        us.append(sum(ds)-sum(us))
        U=F(1,3); V=[]
        for i in range(k):
            V.append((U,F(1)))          # upper vertex
            L=2*ds[i]-U; V.append((L,F(-1)))
            U=2*us[i]-L
        assert U==F(1,3)
        d=F(1,100)
        xs=[(F(0),d),(F(1),F(0)),(F(0),-d),(F(-1),F(0))]
    A=quadA(xs)
    ws=[winding(V,x) for x in xs]
    pred=ws[0]-ws[1]+ws[2]-ws[3]
    # perturb B off the plane slightly (deterministic pseudo-random rationals)
    B=[(v[0],v[1],eps*F((7*j*j+3*j+1)%13-6,7)) for j,v in enumerate(V)]
    res,f,f2=lk_all(A,B,4,seed=n)
    print(n,'windings',ws,'planar-identity pred',pred,'exact lk fan',f,'proj',[r[0] for r in res],'Bsimple',is_simple(B),'Asimple',is_simple(A),'disjoint',disjoint(A,B),'gauss',round(gauss(A,B),4))
    out[n]={'A':[[str(c) for c in v] for v in A],'B':[[str(c) for c in v] for v in B],'lk':f}
json.dump(out,open('lower4_examples.json','w'),indent=0)
