from z3 import *
import sat,val,itertools
from fractions import Fraction as F
def pak(p,m,M0=3):
    n=2*max(p,m)+1;q=4*(M0+n)
    R=lambda x0,x1,x2,x3:(F(x2),F(x3),F(x1),F(x0))   # to (X0,X1,x,w)
    B=[R(1,-(M0+2*r),0,q**(4*r-1)) for r in range(1,p+1)];C=[R(1,M0+2*s,q**(4*s),0) for s in range(1,m+1)]
    t={i:F(q)**(4*i) for i in range(-(m-1),p)}
    return B,C,t
for p,m in ((3,3),(4,4),(4,5),(5,5)):
    B,C,t=pak(p,m)
    for o in ('-','JK'):
        X=sat.Mod(p,m,useJ='J' in o,useK='K' in o);X.s.add(val.fix(X,B,C,t));print('Pak',p,m,o,X.s.check(),flush=True)
