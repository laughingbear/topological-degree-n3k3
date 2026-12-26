import sys, time, math, itertools
sys.path.insert(0,'/home/claude/blitz-D-2026-12-26/step5/cp-break')
sys.path.insert(0,'/home/claude/blitz-D-2026-12-26/readers/B381')
import construct
from own_check_A import check
for (A,R) in [(5,2),(7,5),(16,12),(30,20),(48,32),(9,20),(30,3)]:
    t=time.time(); r=None
    for init in itertools.product((0,1),repeat=3):
        try:
            r=construct.build(A,R,init); break
        except AssertionError as e: err=e
    if r is None: print(A,R,'author build FAILED',err); continue
    res=check(r['m'],r['start'],[(f[1],f[2]) for f in r['flips']],r['members'])
    m=r['m']
    print('A=%d R=%d init=%s'%(A,R,init),res,'formula',A*R+math.ceil(R/2)-1,'m=2A+4R-2:',2*A+4*R-2,'(m+2)^2/32=%.1f m^2/32=%.1f'%((m+2)**2/32,m*m/32),'%.1fs'%(time.time()-t))
