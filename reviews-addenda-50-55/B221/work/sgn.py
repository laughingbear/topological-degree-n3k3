# B221 own sign program: point positions are REAL; unknown are only the signs of the 4x4 determinants of the vectors of the named corners.
import itertools as I
from pysat.solvers import Solver
class Signs:
    """one solver per number n of points; variable of the sorted 4-set"""
    pool={}
    def __new__(c,n):
        if n not in c.pool:
            s=c.pool[n]=object.__new__(c);s.n=n;s.v={T:i+1 for i,T in enumerate(I.combinations(range(n),4))};s.top=len(s.v)
            s.S=Solver(name='cadical195') if False else Solver(name='glucose4');s.gp=0
            for A in I.combinations(range(n),2):
                for a,b,c_,d in I.combinations([x for x in range(n) if x not in A],4):
                    t=[(s.l(*A,a,b),s.l(*A,c_,d)),(-s.l(*A,a,c_),s.l(*A,b,d)),(s.l(*A,a,d),s.l(*A,b,c_))]
                    for g in(1,-1):
                        for e in I.product((1,-1),repeat=3):
                            s.S.add_clause([z for (x,y),w in zip(t,e) for z in(-w*x,-g*w*y)]);s.gp+=1
        return c.pool[n]
    def l(s,*t):
        q=1
        for i in range(4):
            for j in range(i):q*=-1 if t[j]>t[i] else 1
        return q*s.v[tuple(sorted(t))]
def facts(sh,named,own,ends=(0,1),drop_p2=False):
    """real facts among the named corners (list of shape corners; named[0],named[1]=p,q): (T,side,B) in indices of the list. P1',P2' as in B218."""
    ix={c:i for i,c in enumerate(named)};mask=sum(1<<c for c in named)
    for T in I.combinations(sorted(named),4):
        for o,b in zip((1,-1),sh.B[T]):
            if b&~mask:continue
            Bc=[c for c in named if b>>c&1];t=[ix[c] for c in T];B=[ix[c] for c in Bc]
            al=set(t)|set(B)
            if 0 not in al and 1 not in al:continue
            if len(al-{0,1})<3 and not(not B and frozenset(al-{0,1}) in own) and not drop_p2:continue
            yield T,o,Bc
def lam(sg_,sh,ix,five,i):
    R=tuple(x for x in five if x!=i);return -sh.side(R,i)*sg_.v_of(R,ix)
def clauses(sh,named,own,kinds=(),drop_p2=False,gs=None):
    """kinds: (v,u,(c1,c2,c3),kind) with shape corners; gs: shape corner g for parity, must be the last of named_g"""
    pts=list(named)+([gs] if gs is not None else []);ix={c:i for i,c in enumerate(pts)};S=Signs(len(pts));C=[]
    # literal of the sorted shape 4-set
    L=lambda R:S.l(*[ix[c] for c in R]);la=lambda five,i:-sh.side(tuple(x for x in five if x!=i),i)*L([x for x in five if x!=i])
    def odd(ls):    # odd number of true literals... product of signs +1 for five literals
        for e in I.product((1,-1),repeat=len(ls)):
            pr=1
            for x in e:pr*=x
            if pr<0:C.append([-x*y for x,y in zip(e,ls)])
    nf=0
    for T,o,B in facts(sh,named,own,drop_p2=drop_p2):
        nf+=1
        if not B:C.append([o*L(T)])
        for v in B:
            f=tuple(sorted(T+(v,)));ls=[la(f,i) for i in f];odd(ls)      # odd number of positive lambda
            if len(B)==1:       # not exactly three; one positive only in T
                for tr in I.combinations(ls,3):
                    rest=[x for x in ls if x not in tr];C.append([-x for x in tr]+[rest[0]]);C.append([-x for x in tr]+[rest[1]])
                C.append([-la(f,v)]+[la(f,next(i for i in f if i!=v))])
        if gs is not None:
            ls=[o*L(T)]+[S.l(*[ix[gs] if y==i else ix[y] for y in T]) for i in T];odd(ls)
    for v,u,t,kd in kinds:
        f=tuple(sorted((v,u)+t));pos=f if kd=='5' else (u,) if kd=='X' else (kd,)
        for i in f:C.append([la(f,i) if i in pos else -la(f,i)])
    return S,C,nf,L,la
def solve(S,C,block=None):
    S.top+=1;a=S.top
    for c in C:S.S.add_clause(c+[-a])
    r=S.S.solve(assumptions=[a]);m=S.S.get_model() if r else None
    if block is None:S.S.add_clause([-a]);return r,m
    return r,m,a
