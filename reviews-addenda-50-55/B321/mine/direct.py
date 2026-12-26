from fractions import Fraction as F
import facecheck as fc
Y={1:[0,3799,-4360,11,550],2:[266,19215,-27830,0,8349],3:[1111,73,-1850,666,0],4:[897050554,0,-1729567096,800496675,32019867]}
g=fc.g; h=fc.h
for m in (4,9,25):
    A={i:[h[r]*F(g[r])**(-i) for r in range(5)] for i in range(1-m,4)}
    B={1:(1,0,0,0,0),2:(0,0,0,1,0),3:(0,0,0,0,1),4:(0,1,0,0,0)}
    C={k:[F(g[r])**k for r in range(5)] for k in range(1,m+1)}
    pts=[('a',i,v) for i,v in A.items()]+[('b',j,v) for j,v in B.items()]+[('c',k,v) for k,v in C.items()]
    ok=True
    for j in range(1,5):
        for k in range(1,m+1):
            y=[F(Y[j][r])*F(g[r])**(-k) for r in range(5)]
            tri={('a',j-k),('b',j),('c',k)}
            for t,i,v in pts:
                val=sum(a*b for a,b in zip(y,v))
                ok&= (val==0) if (t,i) in tri else (val>0)
    print('m',m,'given functionals exact:',ok)
