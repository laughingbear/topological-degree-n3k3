import sys,re,json
from direct import *
from signmodel import read_patterns,Geo
P={x.id:x for x in read_patterns(sys.argv[1])}
rng=np.random.default_rng(0)
for l in open(sys.argv[2]):
    if not l.startswith('REAL'): continue
    i=l.split()[3];pt=P[i];g1=re.search(r'\(ring\.\.,p,q\) (\[.*?\]) X= (\[\[.*?\]\]) W\(named\)= (\[\[.*\]\])',l)
    M,X,Wn=[json.loads(g1.group(j)) for j in (1,2,3)];X=np.array(X);V=len(X);F=neigh(X);assert F
    best=None
    for tr in range(3000):
        W=rng.normal(size=(V,4));
        for a,b in zip(M,Wn): W[a]=b
        s=Star(X,W,F,M[-2],M[-1]);n=pt.n
        ch=[(f,u) for f,u,C in s.charges() if set(C)<=set(M)]
        nodes=[frozenset(s.pos[M[c]] for c in nd) for nd in pt.nodes]
        idx=[[set(x) for x in s.N].index(set(y)) for y in nodes]
        D=s.damage();tot=sum(D[j] for j in idx)
        kinds=[(o,s.clean({'p':M[-2],'q':M[-1]}[o[1]],[M[c] for c in o[2]])) for o in pt.obj if o[0]!='S']
        if best is None or tot<best[0]: best=(tot,ch,kinds,D,idx,s.N,s.R)
        if s.V==len(M): break
    ok=all(k is not None for _,k in best[2]) and all((k[2] if o[0] in 'HM' else True) and (k[0]=='5' if o[0]=='M' else True) for o,k in best[2])
    print('pattern',i,'rho',pt.rho,'V',V,'ring',best[6],'tree',best[5],'part',best[4],'\n  damage of part',best[0],'(whole star',best[3],') named broken facts',best[1],'\n  listed triangles (kind,inner sides,hidden in surface; None=not clean):',best[2],'\n  ALL CLEAN AS LISTED:',ok,' COUNTEREXAMPLE:',ok and best[0]<pt.rho)
