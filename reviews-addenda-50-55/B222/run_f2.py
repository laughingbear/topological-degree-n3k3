# own encoder, P1' P2' P3 strict, on every pattern: order: objects without W tetrahedra, with them, then the same with parity
import sys,time
from pats import *; from mysat import M
import mysat
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for p in read('/home/claude/gap1/B222/w220/p2.pat')[lo:hi]:
    tok,ring,rown,W,own=info(p); t0=time.time(); res=None
    for par in (False,True):
        if par and p['mode']=='nopar' : break
        m=M(p['n'],ring,rown,par); m.start()
        for nm,T in (('objects',tok),('with part',tok+W)):
            try: r=m.solve(T,1500)
            except TimeoutError: r='TIME'
            if r is not None and r!='TIME': res=(nm,'parity' if par else 'nopar',len(m.facts)); break
        if res: break
    print(p['id'],'n',p['n'],'mode',p['mode'],'IMPOSSIBLE '+str(res) if res else 'NOT IMPOSSIBLE '+str(r),'%.0fs'%(time.time()-t0),flush=True)
