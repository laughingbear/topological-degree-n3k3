import sys, json, random; sys.path.insert(0,'/home/claude/review80/rev')
from pencil import *
W='/tmp/scan/review76/review76/work/'
names=sys.argv[1:]
for f in names:
    H=[tuple(p) for p in json.load(open(f if f.startswith('/') else W+f))['H']]
    x=xH(H); x2=xH(H,9)
    if x<0: H=[(-a,b,c,e) for (a,b,c,e) in H]; x=xH(H)
    out={'f':f.split('/')[-1],'n':len(H),'x':x,'x_check':abs(x2)==abs(x)}
    for lab,beta,tau in [('P2',1,'minus'),('ceil',0.5,'minus'),('noTau',1,'none'),('ALL',1,'both')]:
        out[lab]=exact_G(H,x,beta,tau)[0]
    print(json.dumps(out),flush=True)
