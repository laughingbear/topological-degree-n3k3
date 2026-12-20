import sys, json, random; sys.path.insert(0,'/home/claude/review80/rev')
from pencil import *; from evalsys import evaluate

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
