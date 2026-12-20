import sys, json; sys.path.insert(0,'/home/claude/review80/rev')
from pencil import *; from evalsys import evaluate
from b3arg_lib import argmin
C='/home/claude/review80/climbs/'
f=sys.argv[1]; var='ALL' if 'ALL' in f else 'P2'
recs=[json.loads(l) for l in open(C+f)]
cand=[r for r in recs if 'H' in r]
# best logged (lowest G); also every VIOLATION record
seen=set()
for r in cand[-3:]:
    H=[tuple(p) for p in r['H']]; key=json.dumps(H)
    if key in seen: continue
    seen.add(key)
    x=xH(H); flip=False
    if x<0: H=[(-a,b,c,e) for (a,b,c,e) in H]; x=xH(H); flip=True
    G,Q=argmin(H,x,1,'both' if var=='ALL' else 'minus'); e=evaluate(H,Q)
    extra=e['tau_p'] if var=='ALL' else 0
    print(json.dumps({'log':f,'logged_G':r.get('G'),'logged_x':r.get('x'),'exact_x':x,'exact_G':G,
       'indep_G':e['SP']+e['tau_m']+extra+e['m']-e['x'],'SP':e['SP'],'tau-':e['tau_m'],'tau+':e['tau_p'],'m':e['m'],'crit':e['crit_ok']}),flush=True)
    if G<0: json.dump({'H':H,'q':Q,'G':G,'x':x},open(f'runs/b6_viol_{f}.json','w'))
