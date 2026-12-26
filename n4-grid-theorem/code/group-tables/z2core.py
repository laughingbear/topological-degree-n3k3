import sys;sys.argv=['x','2','nocircle']
src=open('z2.py').read();src=src[:src.index("a=src.index('roots=sorted')")] ;
raw=src;exec(raw)
v3=open('../grid2/coord/v3.py').read();a=v3.index('roots=sorted');b=v3.index('# lifts:');exec(v3[a:b])
import collections
inv={i:q for q,i in num.items()}
cl=list(base)
def solve(cs,rnd=0):
    random.seed(rnd);S=Solver(name='cadical153');S.delete()
    S=Solver(name='glucose4');sel={}
    N=len(num)
    for i,c in enumerate(cs):S.add_clause([-(N+1+i)]+list(c))
    r=S.solve(assumptions=[N+1+i for i in range(len(cs))])
    k=None if r else [cs[l-N-1] for l in S.get_core()]
    S.delete();return k
best=None
for r in range(12):
    random.seed(r);random.shuffle(cl);k=cl
    while 1:
        k2=solve(k,r)
        if len(k2)>=len(k):break
        k=k2
        random.shuffle(k)
    i=0
    while i<len(k):
        t=solve(k[:i]+k[i+1:])
        if t is None:i+=1
        else:k=[c for c in k if c in set(t)]
    if best is None or len(k)<len(best):best=k;print('core',len(k),flush=True)
nm=lambda i:pts[i][0]+''.join(map(str,pts[i][1]))
for c in sorted(best,key=len):print(' v '.join(('+' if l>0 else '-')+'['+' '.join(nm(p) for p in inv[abs(l)])+']' for l in c))
