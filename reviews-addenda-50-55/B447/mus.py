import itertools as I,random,sys,time
from f2 import *
# gluing: representative literal per class
WW=W1+W2; par={v:(v,1) for v in var.values()}
def find(v):
    s=1
    while par[v][0]!=v: s*=par[v][1]; v=par[v][0]
    return v,s
for w in WW[1:]:
    for q in I.combinations(range(6),4):
        x=lit(tuple(WW[0][i] for i in q));y=lit(tuple(w[i] for i in q))
        (a,s),(b,t)=find(abs(x)),find(abs(y)); s*=1 if x>0 else -1;t*=1 if y>0 else -1
        if a!=b: par[b]=(a,s*t)
        else: assert s==t
print('classes',len({find(v)[0] for v in par}))
def red(c):
    r=set()
    for l in c:
        v,s=find(abs(l)); r.add(v*s if l>0 else -v*s)
    return None if any(-l in r for l in r) else tuple(sorted(r))
def rl(cs): return sorted({r for r in map(red,cs) if r is not None})
g=rl(G());f=F()
fs={'F1':rl([c for c in f if len(c)==4]),'F2':rl([c for c in f if len(c)==5]),'both':rl(f)}
rng=random.Random(int(sys.argv[1]))
best=None;t0=time.time()
from pysat.solvers import Glucose4
def core(cs):
    s=Glucose4();n=500
    for i,c in enumerate(cs): s.add_clause(list(c)+[-(n+i)])
    r=s.solve(assumptions=[n+i for i in range(len(cs))])
    if r: return None
    return [cs[i-n] for i in s.get_core()]
which=sys.argv[2]
while time.time()-t0<float(sys.argv[3]):
    cs=fs[which]+g; 
    k=0
    while k<12:
        rng.shuffle(cs);n=core(cs)
        k=k+1 if len(n)>=len(cs)*.97 else 0
        cs=n
    # deletion
    i=0
    while i<len(cs) and time.time()-t0<float(sys.argv[3]):
        n=core(cs[:i]+cs[i+1:])
        if n is None:i+=1
        else:
            S=set(n);cs=[c for c in cs if c in S]
    if best is None or len(cs)<len(best):
        best=cs;print(which,len(cs),'vars',len({abs(l) for c in cs for l in c}),'units',sum(len(c)==1 for c in cs),round(time.time()-t0),flush=True)
        open('mus_%s.txt'%which,'w').write('\n'.join(map(str,cs)))
