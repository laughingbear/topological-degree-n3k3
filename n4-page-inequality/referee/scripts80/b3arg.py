import sys, json, random; sys.path.insert(0,'/home/claude/review80/rev')
from pencil import *; from evalsys import evaluate
W='/tmp/scan/review76/review76/work/'
def argmin(H,x,beta=1,tau='minus'):
    n=len(H); C=[]
    for k in range(n):
        ws,_=page_cells(H,k); d={}
        for w in ws:
            P,a,b=tip_data(H,k,w); t=(1 if (a>0 and b<0) else 0) if tau=='minus' else ((1 if a!=b else 0) if tau=='both' else 0)
            if (a,b) not in d or P+t<d[(a,b)][0]: d[(a,b)]=(P+t,w)
        C.append(d)
    best=None
    for s0 in C[0]:
        cost={s0:(C[0][s0][0],[s0])}
        for k in range(1,n):
            new={}
            for s in C[k]:
                c,p=min(((c+beta*(sp[1]!=s[0]),p) for sp,(c,p) in cost.items()),key=lambda t:t[0]); new[s]=(c+C[k][s][0],p+[s])
            cost=new
        for s,(c,p) in cost.items():
            tot=c+beta*(s[1]!=s0[0])
            if best is None or tot<best[0]: best=(tot,p)
    return best[0]-x,[C[k][best[1][k]][1] for k in range(n)]
for f in sys.argv[1:]:
    H=[tuple(p) for p in json.load(open(W+f))['H']]; x=xH(H)
    if x<0: H=[(-a,b,c,e) for (a,b,c,e) in H]; x=xH(H)
    G,Q=argmin(H,x); e=evaluate(H,Q)
    print(f, 'G',G, 'indep: x',e['x'],'SP',e['SP'],'tau-',e['tau_m'],'m',e['m'],'crit',e['crit_ok'],'G_indep',e['SP']+e['tau_m']+e['m']-e['x'], e['word'])
    json.dump({'H':H,'q':Q,'G':G},open(f'runs/b3_argmin_{f}','w'))
    # constancy test: random points inside each cell
    rng=random.Random(3); bad=0; tot=0
    for k in range(len(H)):
        ws,rays=page_cells(H,k)
        for i,w in enumerate(ws):
            u,v=rays[i],rays[(i+1)%len(rays)]
            ref=tip_data(H,k,w)
            for _ in range(3):
                s,t=rng.randint(1,10**6),rng.randint(1,10**6); d=(s*u[0]+t*v[0],s*u[1]+t*v[1])
                a,b=(det4(H[k],H[(k+1)%len(H)],R1,A_),det4(H[k],H[(k+1)%len(H)],R2,A_)),(det4(H[k],H[(k+1)%len(H)],R1,B_),det4(H[k],H[(k+1)%len(H)],R2,B_))
                dab=a[0]*b[1]-a[1]*b[0]; cdb=d[0]*b[1]-d[1]*b[0]; cad=a[0]*d[1]-a[1]*d[0]
                w2=tuple(sg(dab)*(cdb*X+cad*Y) for X,Y in zip(A_,B_))
                tot+=1; bad+= tip_data(H,k,w2)!=ref
    print('  constancy test', bad,'/',tot)
