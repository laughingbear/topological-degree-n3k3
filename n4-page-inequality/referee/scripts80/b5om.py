import sys, json, random, time; sys.path.insert(0,'/home/claude/review79/rev')
from geo import *
import pages, omega_rev
which=sys.argv[1]
if which=='b4':
    d=json.load(open('/home/claude/review80/code/P2_violation_n18_pages.json')); H=[tuple(v) for v in d['H']]; ws=[tuple(v) for v in d['pages_q']]
    for M in (10**12, 10**15):
        t=time.time(); R=omega_rev.analyse(H, ws, mode='page', M=M, do_max=False, check_loops=0)
        print(json.dumps({'M':M,**{k:R.get(k) for k in ('x','Omega_min','SP','tau','ND','feasible')},'secs':round(time.time()-t)}),flush=True)
elif which=='coh':
    d=json.load(open('P2_violation_coherent_n18.json')); H=[tuple(v) for v in d['H']]; ws=[tuple(v) for v in d['pages_q']]
    R=omega_rev.analyse(H, ws, mode='page', M=10**12, do_max=False, check_loops=0)
    print(json.dumps({k:R.get(k) for k in ('x','Omega_min','SP','tau','ND','feasible')}),flush=True)
else:
    recs=[json.loads(l) for l in open('/home/claude/review80/climbs/omc18.log')]; r=[r for r in recs if 'H' in r][-1]
    H=[tuple(p) for p in r['H']]
    x=x_of(H,0)
    if x<0: H=[(-a,b,c,d) for (a,b,c,d) in H]
    for s in (4,5,6):
        rr=rvec(random.Random(3),10**7); ws,SP=pages.min_pages(H,random.Random(s),rr)
        R=omega_rev.analyse(H, ws, mode='page', M=10**12, do_max=False, check_loops=0)
        print(json.dumps({'seed':s,'logged':r['Omega_page'],**{k:R.get(k) for k in ('x','Omega_min','SP','tau','ND')}}),flush=True)
        json.dump({'H':H,'ws':ws},open(f'runs/omc18_pages_seed{s}.json','w'))
