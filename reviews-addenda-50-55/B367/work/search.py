# exact search for (+) configurations with a big family; members found by sampling heights exactly
import random, itertools, sys
from fractions import Fraction as Fr
random.seed(5)
def ev(p,v): return p[0]*v[0]+p[1]*v[1]+p[2]
def members(P,Q,X,hs):
    out={}
    for s in hs:
        # gamma(s)=min_x max_{p,q} root
        best=None
        for t,h in X:
            r=max(-((p[1]+t*q[1])*s+p[2]+t*q[2]-h)/(p[0]+t*q[0]) for p in P for q in Q)
            if best is None or r<best: best=r
        v=(best,s)
        a=[ev(p,v) for p in P]; b=[ev(q,v) for q in Q]; f=min(a); g=min(b)
        c=[f+t*g-h for t,h in X]
        if a.count(f)==1 and b.count(g)==1 and c.count(0)==1:
            out.setdefault((a.index(f),b.index(g),c.index(0)),v)
    return out
def fam(ms):
    best=[]
    def rec(i,cur,us):
        nonlocal best
        if len(cur)+len(ms)-i<=len(best): return
        if i==len(ms): best=cur; return
        m=ms[i]; k={('a',m[0],m[1]),('b',m[0],m[2]),('c',m[1],m[2])}
        if not k&us: rec(i+1,cur+[m],us|k)
        rec(i+1,cur,us)
    rec(0,[],frozenset()); return best
n=int(sys.argv[1]); N=int(sys.argv[2]); hs=[Fr(k,4) for k in range(-80,81)]
R=random.randint; B=0
for _ in range(N):
    P=[(Fr(R(1,9)),Fr(R(1,9)),Fr(R(-12,12))) for _ in range(n)]
    Q=[(Fr(R(1,9)),Fr(-R(1,9)),Fr(R(-12,12))) for _ in range(n)]
    X=[(Fr(R(1,8),R(1,4)),Fr(R(-12,12))) for _ in range(n)]
    d=members(P,Q,X,hs); F=fam(sorted(d))
    if len(F)>B:
        B=len(F); print(B,[tuple(map(str,p)) for p in P],[tuple(map(str,p)) for p in Q],[tuple(map(str,x)) for x in X]); print([(m,tuple(map(str,d[m]))) for m in F],flush=True)
