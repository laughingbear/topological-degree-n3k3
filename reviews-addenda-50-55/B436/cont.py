from srch import *
from real import test
x1,x2=None,None
runs={'A':(18,lambda k:7,1,1,(0.7518075814101339,0.07396749313495916,0.002173906582120174,-0.021521947090405197)),
'B':(20,lambda k:2*k-9,1,1,(0.30426310364718456,0.08540596979027218,-0.006664906021738466,-0.02968612204199217))}
for nm,(k0,mf,sg,o,x) in runs.items():
    for k in (k0,k0+1,k0+2,k0+4,30,40,60):
        P=Prob(mf(k),k,o=o,sg=sg); x0=x
        x,b=opt(P,x,it=100000,tm=25,step=.02)
        print(nm,k,'m',mf(k),'start',P.score(x0),'opt',b,x.tolist(),flush=True)
        if b[0]<=0: break
        if k in(30,): print('   EXACT',test(k,x.tolist()),flush=True)
