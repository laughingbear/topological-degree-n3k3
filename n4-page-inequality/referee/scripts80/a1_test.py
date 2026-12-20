import sys, random, json; sys.path.insert(0,'/home/claude/review80/rev')
from rq import *
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
stats=dict(n=0,ident_fail=0,perj_fail=0,y0_fail=0,osc_fail=0,lk_fail=0,deg=0,maxratio_osc=0,max_y0ratio=0)
for t in range(N):
    n=rng.randint(4,12); nK=rng.randint(3,14)
    try:
        H,nr,n0,K=instance(rng,n,nK)
        r=check(H,nr,n0,K,rng,npts=60)
    except (Deg,AssertionError) as e:
        stats['deg']+=1; continue
    stats['n']+=1
    stats['ident_fail']+= not r['ident']; stats['perj_fail']+= not r['perj']
    stats['y0_fail']+= not r['y0_new']; stats['osc_fail']+= not r['osc_ok']
    stats['lk_fail']+= abs(r['lk'])>r['new']
    stats['maxratio_osc']=max(stats['maxratio_osc'], 2*r['osc_all']/(n+r['nlong']))
    if r['c0']: stats['max_y0ratio']=max(stats['max_y0ratio'], 4*abs(r['y0'])/((n+r['b0'])*r['c0']))
print(json.dumps(stats))
