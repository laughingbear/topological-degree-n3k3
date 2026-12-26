from sph2 import *
for n,s in((20,1),(40,1),(60,1)):
    K=flipshort(n,s);check(K) if n<80 else None
    f=feats(K);dg=defaultdict(int)
    for t in K:
        for e in itertools.combinations(t,2):dg[e]+=1
    print(n,' '.join(f'{k}={v:.3f}' if isinstance(v,float) else f'{k}={v}' for k,v in f.items()),'D',max(dg.values()),'stay',['%.2f'%x for x in stay(K)],flush=True)
