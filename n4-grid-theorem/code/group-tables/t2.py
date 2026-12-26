from lib import *;from gen import *
import sys,time
rg=random.Random(7)
for v in (10,14,18,22,26,30,36):
    ok=0;T=[]
    for r in range(4):
        E=collapsible(v,rg);t=time.time();R,m=realise(v,E,seed=r+1,sec=60);ok+=bool(R);T.append('%.1f'%(time.time()-t));
        if not R:print('  fail',m)
    print('collapsible e=v-3, v',v,'exact',ok,'of 4',T,flush=True)
for e in (6,8,10,14,18,22,26):
    ok=0;T=[]
    for r in range(4):
        E=cubic(e,rg);v=3*e//2;t=time.time();R,m=realise(v,E,seed=r+1,sec=60);ok+=bool(R);T.append('%.1f'%(time.time()-t))
        if not R:print('  fail',m)
    print('cubic: every point in 2 members, e',e,'v',v,'exact',ok,'of 4',T,flush=True)
