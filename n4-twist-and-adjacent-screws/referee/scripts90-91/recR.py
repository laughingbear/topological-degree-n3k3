import sys; sys.path.insert(0,'/home/claude/review90/rev')
import lkw
from lkw import screw, safe
for V in range(8,41,2):
    R=screw(V,V//2-1,V//2-2); Rs=R.twist()
    print(V,'x(R)=',safe(lkw.x,R),'(V/2-1)(V/2-2)=',(V//2-1)*(V//2-2),'x2(R)=',safe(lkw.x2,R),'4-V=',4-V,
          'sigma=',safe(lkw.sigma,R),'x(R*)=',safe(lkw.x,Rs),'x2(R*)=',safe(lkw.x2,Rs),'lambda=x2-x2*=',
          (safe(lkw.x2,R) or 0)-(safe(lkw.x2,Rs) or 0),flush=True)
