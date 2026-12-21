"""criterion of Theorem B (interval arithmetic) : set of rho in [2, n/2) where it holds; check rho <= n/4+1/2 always holds"""
from thmB import G2crit
from fractions import Fraction as Fr
import sys
for n in [5,6,7,8,9,10,20,50,100,400,2000]+list(range(11,301)):
    rs=[rho for rho in range(2,n) if 2*rho<n]
    res={rho:G2crit(n,rho) for rho in rs}
    T=[r for r in rs if res[r]]; U=[r for r in rs if res[r] is None]
    init = T==list(range(2,2+len(T)))
    quarter=[r for r in rs if Fr(r)<=Fr(n,4)+Fr(1,2)]
    qfail=[r for r in quarter if not res[r]]
    if n in (5,6,7,8,9,10,20,50,100,400,2000) or not init or qfail or U:
        print(n,'max rho crit',max(T) if T else None,'ratio %.3f'%((max(T) if T else 0)/n),'initial',init,'undecided',U,'quarter-range fails',qfail)
