# signs-only model of a complete p x m grid in standard position (A on a line). UNSAT = no circle-free grid.
from z3 import *
import itertools,sys,time
class Mod:
    def __init__(S,p,m,cells=None,hub=None,useJ=True,useK=True,times=None,extra=None):
        S.p,S.m=p,m;S.s=Solver();s=S.s
        S.cells=cells or [(j,k) for j in range(p) for k in range(m)]
        S.hub=hub or (lambda j,k:j-k)
        S.I=sorted({S.hub(*c) for c in S.cells},key=str)
        S.names={}
        I=S.I;P=range(p);M=range(m)
        for (n,R) in (('T',I),('B',P),('C',M)):      # total orders: T(i,i2): t_i<t_i2; B(j,j2): b_j INNER than b_j2
            for a,b,c in itertools.permutations(R,3): s.add(Implies(And(S.o(n,a,b),S.o(n,b,c)),S.o(n,a,c)))
        for i in I: S.geom(i)
        for tri in S.oris():                    # linear in time
            for i,j,k in itertools.permutations(I,3):
                btw=And(S.o('T',i,j),S.o('T',j,k));a,b,c=tri(i),tri(j),tri(k)
                s.add(Implies(btw,Not(And(a==c,a!=b))))
        S.pairs()
        S.lemmas(useJ,useK)
    def v(S,*n):
        k='_'.join(map(str,n));return S.names.setdefault(k,Bool(k))
    def o(S,n,a,b):
        return S.v(n,a,b) if str(a)<str(b) else Not(S.v(n,b,a))
    def row(S,i,j,k,k2):   # H_i(j,k)<H_i(j,k2)
        return S.v('R',i,j,k,k2) if k<k2 else Not(S.v('R',i,j,k2,k))
    def col(S,i,k,j,j2):   # H_i(j,k)<H_i(j2,k)
        return S.v('K',i,k,j,j2) if j<j2 else Not(S.v('K',i,k,j2,j))
    def oris(S):
        r=[]
        for j in range(S.p):
            for k,k2 in itertools.combinations(range(S.m),2): r.append(lambda i,j=j,k=k,k2=k2:S.row(i,j,k,k2))
        for k in range(S.m):
            for j,j2 in itertools.combinations(range(S.p),2): r.append(lambda i,j=j,k=k,j2=j2:S.col(i,k,j,j2))
        for g,n in (('b',S.p),('c',S.m)):
            for t in itertools.combinations(range(n),3): r.append(lambda i,g=g,t=t:S.v('O',g,i,*t))
        return r
    def ori(S,i,pts):      # pts sorted left to right, entries ('b',j)/('c',k); + = middle below the segment of the outer two
        a,b,c=pts;g=''.join(x[0] for x in pts)
        if g=='bbc': return S.col(i,c[1],b[1],a[1])
        if g=='bcc': return S.row(i,a[1],b[1],c[1])
        return S.v('O',g[0],i,*sorted(x[1] for x in pts))
    def geom(S,i):
        for nb in range(5):
            nc=4-nb
            for bs in itertools.permutations(range(S.p),nb):
                for cs in itertools.permutations(range(S.m),nc):
                    # bs from outer to inner, cs from inner to outer
                    cond=[S.o('B',bs[x+1],bs[x]) for x in range(nb-1)]+[S.o('C',cs[x],cs[x+1]) for x in range(nc-1)]
                    q=[('b',j) for j in bs]+[('c',k) for k in cs]
                    s4=[S.ori(i,(q[0],q[1],q[2])),S.ori(i,(q[0],q[1],q[3])),S.ori(i,(q[0],q[2],q[3])),S.ori(i,(q[1],q[2],q[3]))]
                    for x,y,z in itertools.combinations(range(4),3):
                        S.s.add(Implies(And(cond+[True]),Not(And(s4[x]==s4[z],s4[x]!=s4[y]))))
    def left(S,i,T,U):     # left ends allow T below U at time i
        (j,k),(j2,k2)=T,U
        return If(S.o('B',j2,j),S.col(i,k,j,j2),S.col(i,k2,j,j2))
    def right(S,i,T,U):
        (j,k),(j2,k2)=T,U
        return If(S.o('C',k2,k),S.row(i,j,k,k2),S.row(i,j2,k,k2))
    def below(S,i,T,U): return And(S.left(i,T,U),S.right(i,T,U))
    def pairs(S):
        s=S.s
        for T,U in itertools.permutations(S.cells,2):
            i,i2=S.hub(*T),S.hub(*U)
            if i==i2:
                if T<U: s.add(Or(S.below(i,T,U),S.below(i,U,T)))
                continue
            c=S.o('T',i,i2)
            if T[0]==U[0]: s.add(Implies(c,Or(S.row(i,T[0],T[1],U[1]),S.row(i2,T[0],T[1],U[1]))));continue
            if T[1]==U[1]: s.add(Implies(c,Or(S.col(i,T[1],T[0],U[0]),S.col(i2,T[1],T[0],U[0]))));continue
            s.add(Implies(c,Or(S.left(i,T,U),S.left(i2,T,U))));s.add(Implies(c,Or(S.right(i,T,U),S.right(i2,T,U))))
            for h in S.I:
                if h not in (i,i2): s.add(Implies(And(S.o('T',i,h),S.o('T',h,i2)),Or(S.left(h,T,U),S.right(h,T,U),S.below(i,T,U),S.below(i2,T,U))))
    def lemmas(S,J,K):
        cs=set(S.cells)
        for T1,T2 in itertools.permutations(S.cells,2):
            t=S.hub(*T1)
            if S.hub(*T2)!=t: continue
            (j,k),(j2,k2)=T1,T2
            for up in (0,1):
                # up=0: T2 below T1, t3<t ; up=1: flip
                lt=(lambda a:a) if up==0 else Not
                base=S.below(t,T2,T1) if up==0 else S.below(t,T1,T2)
                R=lambda i,j,k,k2:lt(S.row(i,j,k,k2));C=lambda i,k,j,j2:lt(S.col(i,k,j,j2))
                for T3 in S.cells:
                    t3=S.hub(*T3)
                    if t3==t: continue
                    od=S.o('T',t3,t) if up==0 else S.o('T',t,t3)
                    if J and T3[0]==j:
                        k3=T3[1];a=[] if k3==k2 else [R(t3,j,k2,k3),R(t,j,k2,k3)]
                        S.s.add(Not(And([base,od,S.o('B',j,j2),C(t,k3,j,j2)]+a)))
                    if J and T3[1]==k:
                        j3=T3[0];a=[] if j3==j2 else [C(t3,k,j2,j3),C(t,k,j2,j3)]
                        S.s.add(Not(And([base,od,S.o('C',k,k2),R(t,j3,k,k2)]+a)))
                    if K and T3[1]==k:
                        S.s.add(Not(And(base,od,S.o('C',k,k2),C(t,k,j,j2),R(t3,j,k2,k),R(t,j,k2,k))))
                    if K and T3[0]==j:
                        S.s.add(Not(And(base,od,S.o('B',j,j2),R(t,j,k,k2),C(t3,k,j2,j),C(t,k,j2,j))))
if __name__=='__main__':
    p,m=int(sys.argv[1]),int(sys.argv[2]);opt=sys.argv[3] if len(sys.argv)>3 else 'JK'
    t0=time.time();X=Mod(p,m,useJ='J' in opt,useK='K' in opt);X.s.set('timeout',int(sys.argv[4])*1000 if len(sys.argv)>4 else 200000)
    r=X.s.check();print(p,m,opt,r,'%.0fs'%(time.time()-t0))
