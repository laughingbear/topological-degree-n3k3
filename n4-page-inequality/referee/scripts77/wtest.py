import sys, json, random
from r77 import *
from drive import min_apexes
rng=random.Random(4)
for f in sys.argv[1:]:
    H=[tuple(p) for p in json.load(open(f))['H']]
    if f14.xH(H,rng)<0: H=[(-a,b,c,d) for (a,b,c,d) in H]
    qs=min_apexes(H,rng); n=len(H); Hp,HE,x,N=setup(H,qs,rng); r=rv(rng,10**7)
    td=[tip_data(H,k,qs[k],r) for k in range(n)]; phi=sum(t[1] for t in td)
    out=[]
    for _ in range(6):
        p=[rand_G(N,k,rng) for k in range(n)]
        lW=lk_fan(HE,poly_edges(p)); nadm=0; nradm=0; es=[]
        for k in range(n):
            d=None
            for _ in range(3):
                try: d=tip_test(H,qs,k,p[k],p[(k+1)%n],HE,N,td[k],rng); break
                except Degenerate: pass
            if d is None: continue
            nadm+=d['padm']; nradm+=d['radm']; es.append(d['e'])
        out.append(dict(lW=lW,padm=nadm,radm=nradm,sum_e=sum(es),max_e=max(es),check=(sum(es)+lW==x-phi)))
    print(f.split('/')[-1],'n',n,'x',x,'T',x-phi,out,flush=True)
