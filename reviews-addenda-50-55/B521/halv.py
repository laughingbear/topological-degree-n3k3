# exact test of the halving and the coordinates (signs +). B521
import random,time
from fractions import Fraction as Fr
from collections import Counter
rng=random.Random(9); st=Counter(); t0=time.time()
def key(g): # direction mod sign as slope order in half-turn starting just after vertical axis
    return Fr(g[1],g[0])
while time.time()-t0<25:
    n,m=rng.randint(1,20),rng.randint(1,40)
    def vec(): 
        while 1:
            a,b=rng.randint(-10**4,10**4),rng.randint(-10**4,10**4)
            if a and b: return (a,b)
    P=[vec() for _ in range(m)];Q=[vec() for _ in range(n)]
    if len({key(g) for g in P+Q})<m+n: continue
    qs=sorted(Q,key=key); arcs=[(None,None,qs)]; done=Counter(); st['conf']+=1; step=0
    ins=lambda g,a:(a[0] is None or key(g)>a[0]) and (a[1] is None or key(g)<a[1])
    Is=rng.randint(1,4)
    while step<Is:
        step+=1; new=[]; ncfg=0; up=Counter(); uq=Counter()
        for lo,hi,q in arcs:
            h=len(q)//2; allk=sorted(key(g) for g in P+Q)
            # cut between q[h-1] and q[h] avoiding all directions
            if len(q)>=2: a,b=key(q[h-1]),key(q[h])
            elif len(q)==1: a,b=key(q[0]),(hi if hi is not None else key(q[0])+1)
            else: a,b=(lo if lo is not None else (hi-1 if hi is not None else Fr(0))),(hi if hi is not None else (lo+1 if lo is not None else Fr(1)))
            c=a+(b-a)/2
            while c in allk: c=a+(c-a)*Fr(7,11)
            L=(lo,c,[g for g in q if key(g)<c]);R=(c,hi,[g for g in q if key(g)>c]); new+=[L,R]
            for A,B in ((L,R),(R,L)):
                for s in (1,-1):
                    for s2 in (1,-1):
                        ncfg+=1
                        Pc=[g for g in P if ins(g,A) and (g[0]>0)==(s>0)]; Qc=[g for g in B[2] if (g[0]>0)==(s2>0)]
                        for g in Pc: up[g]+=1
                        for g in Qc: uq[g]+=1
                        for g in Pc:
                            for k in Qc: done[(g,k)]+=1
                        if Pc and Qc:
                            # d.p>0>d.q and e.p>0,e.q>0 : normals of cut line and of the line {direction vertical}: general: search among normals of extremes
                            s1=s;  # P in s*(right half), slopes on one side of c, Q in s2*(right half) other side
                            cut=(-c,Fr(1)); vert=(Fr(1),Fr(0))
                            def sg(d): return {(d[0]*g[0]+d[1]*g[1]>0) for g in Pc},{(d[0]*g[0]+d[1]*g[1]>0) for g in Qc}
                            a1=sg(cut); assert len(a1[0])==len(a1[1])==1
                            big=10**9
                            # second functional: vertical tilted towards cut
                            a2=sg(vert); assert len(a2[0])==len(a2[1])==1
                            same=lambda t:t[0]==t[1]
                            assert same(a1)!=same(a2)   # one separates, one does not -> signs (+) after signs of d,e
                            st['cfg']+=1
        assert ncfg==4*2**step
        assert all(up[g]==2 for g in P) and all(uq[g]==2 for g in Q)
        arcs=new
    assert max(done.values(),default=0)<=1
    rest=sum(sum(ins(g,a) for g in P)*len(a[2]) for a in arcs)
    assert rest+len(done)==m*n and rest<=m*(Fr(n,2**Is)+1); st['ok']+=1
print(st)
