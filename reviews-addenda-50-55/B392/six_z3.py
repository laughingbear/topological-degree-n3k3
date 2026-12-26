# B392: rule test (my statement, window version) of the six-list in a fixed order of times
import sys,time
import rules5
from fractions import Fraction as F
SIX=[(1,6,7),(2,5,7),(0,6,8),(1,4,9),(2,3,9),(0,4,10)]
for digits in sys.argv[2:]:
    fam=[SIX[int(c)-1] for c in digits]
    t0=time.time()
    r,Q,times=rules5.solve(11,fam,int(sys.argv[1]),order=list(range(6)))
    extra=''
    if r=='sat':
        mem,bad,tests=rules5.check_rules(11,Q,fam,times,window=(F(0),F(1)))
        extra=' model re-checked: members %s, R5 violations %d'%(mem,bad)
    print(digits,r,'%.1fs'%(time.time()-t0),extra,flush=True)
