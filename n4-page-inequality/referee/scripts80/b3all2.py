import sys, json, random; sys.path[:0]=['/home/claude/review80/rev','/home/claude/omega','/home/claude/review78','/home/claude/w15/lib','/home/claude/w15']
from pencil import *
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from r69 import rec, randP
W='/tmp/scan/review76/review76/work/'
which=sys.argv[1]
logs={}
for L in open('/home/claude/review80/code/'+('dpN.log' if which=='named' else 'dpR.log')):
    d=json.loads(L); logs[d['label']]=d
if which=='named':
    srcs=[(f,[tuple(p) for p in json.load(open(W+f))['H']]) for f in ['best_W_10_7611.json','best_W_14_7611.json','best_W_24_7611.json','best_T5_10_7612.json','best_T5_14_7612.json','best_T5_18_7612.json','best_T5_22_7613.json','best_N_12_7614.json','best_N_18_7614.json','best_N_24_7614.json']]
    srcs.append(('appB',[tuple(p) for p in json.load(open('/home/claude/omega/appB.json'))['H']]))
    srcs+=[(f'rec{n}',rec(n,random.Random(n))) for n in range(7,26,2)]
else:
    srcs=[(f'rand{[8,10,12,14,16][s%5]}#{s}',randP([8,10,12,14,16][s%5],random.Random(70000+s))) for s in range(int(sys.argv[2]),int(sys.argv[3]))]
for lab,H in srcs:
    try:
        x=xH(H)
        if x<0: H=[(-a,b,c,e) for (a,b,c,e) in H]; x=xH(H)
        o={'label':lab,'x':x,'x_log':logs.get(lab,{}).get('x')}
        for nm,beta,tau in [('P2',1,'minus'),('ceil',0.5,'minus'),('noTau',1,'none'),('ALL',1,'both')]:
            o[nm]=exact_G(H,x,beta,tau)[0]; o[nm+'_log']=logs.get(lab,{}).get(nm)
        print(json.dumps(o),flush=True)
    except Exception as e: print(json.dumps({'label':lab,'err':repr(e)}),flush=True)
