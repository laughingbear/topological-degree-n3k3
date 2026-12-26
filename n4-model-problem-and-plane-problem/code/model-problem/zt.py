from alt import *
import zz
from fractions import Fraction as F
from glueX import sep
for N in (4,6,8):
    A=zz.zplus(N)
    for nm,C in (('Z',A),('ZZ',sep(A,zz.rev(A),F(10)**40))):
        W=trace(*C,Y=-F(10)**9);h,b=runs(W);print(nm,N,len(W),dict(sorted(h.items())),b[:3],flush=True)
