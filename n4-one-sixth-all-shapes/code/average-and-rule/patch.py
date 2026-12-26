"""Finite test of the equality rule for the bound 1/6.
n corners. Unknown signs: P[S] for 5 corners (orientation of the points), C[Y] for 4 corners (determinant of the vectors).
Both must satisfy the three-term Grassmann-Pluecker sign rules (necessary for real points and real vectors).
G[r][t]: t is a tetrahedron of the big shape's surface and everything within r moves of it obeys the rule.
H[r][v,T]: T is a tetrahedron filling the hole at v (v is the only corner beyond T), same meaning of r.
Z: extra corners in general position to the piece (for almost every such corner the parity rule holds).
"""
import itertools, sys, time
from pysat.solvers import Solver
comb=itertools.combinations
class Patch:
    def __init__(s,n,nz=0,parity=True):
        s.n=n; s.nz=nz; s.N=n+nz; s.pt=range(n); s.cl=[]; s.nv=0
        s.P={S:s.new() for S in comb(range(s.N),5)}
        s.C={Y:s.new() for Y in comb(range(s.N),4)}
        s.gp(s.P,5); s.gp(s.C,4)
        s.parity=parity; s.xcache={}
    def new(s): s.nv+=1; return s.nv
    def lit(s,D,seq):
        inv=sum(1 for i in range(len(seq)) for j in range(i) if seq[j]>seq[i])
        v=D[tuple(sorted(seq))]; return v if inv%2==0 else -v
    def gp(s,D,r):
        for A in comb(range(s.N),r-2):
            rest=[i for i in range(s.N) if i not in A]
            for a,b,c,d in comb(rest,4):
                L=[s.lit(D,A+x) for x in((a,b),(c,d),(a,c),(b,d),(a,d),(b,c))]
                # terms: +ab.cd, -ac.bd, +ad.bc must not all have the same sign
                for sg in itertools.product((1,-1),repeat=6):
                    if sg[0]*sg[1]==-sg[2]*sg[3]==sg[4]*sg[5]: s.cl.append([-x*y for x,y in zip(sg,L)])
    def eq(s,cond,a,b): # cond -> a==b
        s.cl.append(cond+[-a,b]); s.cl.append(cond+[a,-b])
    def xor(s,a,b): # variable equal to a*b as signs (+ if equal)
        k=(a,b)
        if k not in s.xcache:
            v=s.new(); s.xcache[k]=v
            s.cl+= [[-v,-a,b],[-v,a,-b],[v,a,b],[v,-a,-b]]
        return s.xcache[k]
    def lam(s,S,i): # sign of the face S-i of the 4-simplex S under the map
        S=tuple(sorted(S)); k=S.index(i); Y=S[:k]+S[k+1:]
        v=s.xor(s.C[Y],s.P[S]); return v if k%2==0 else -v
    def side(s,t,e): return s.lit(s.P,tuple(sorted(t))+(e,))
    def facet(s,g,t): # g -> t is a surface tetrahedron (all corners on one side), positive
        o=[e for e in range(s.N) if e not in t]
        for e in o: s.eq([-g],s.side(t,e),s.C[tuple(sorted(t))])
    def hole(s,h,v,T):
        o=[e for e in range(s.N) if e not in T and e!=v]
        for e in o: s.eq([-h],s.side(T,e),-s.side(T,v))
    def par(s,z,Y): # list of 4 literals whose product = parity (+ = even number of negative coefficients of z in Y)
        return [s.lit(s.C,(z,)+tau) for tau in comb(tuple(sorted(Y)),3)]
    def parrule(s,cond,z,Y,want): # cond (list of lits, negated) -> product = want
        L=s.par(z,Y)
        for sg in itertools.product((1,-1),repeat=4):
            if sg[0]*sg[1]*sg[2]*sg[3]!=want: s.cl.append(cond+[-x*y for x,y in zip(sg,L)])
    def build(s,R):
        pt=s.pt; s.G=[{t:s.new() for t in comb(pt,4)} for _ in range(R+1)]
        s.H=[{(v,T):s.new() for T in comb(pt,4) for v in pt if v not in T} for _ in range(R+1)]
        s.B={} # type variable of a hole tetrahedron: + = all five faces positive
        srt=lambda x: tuple(sorted(x))
        for r in range(R+1):
            for t,g in s.G[r].items():
                if r: s.cl.append([-g,s.G[r-1][t]])
                else:
                    s.facet(g,t)
                    if s.parity:
                        for z in range(s.n,s.N): s.parrule([-g],z,t,1)
                if r:
                    for v in t:
                        tau=[i for i in t if i!=v]; o=[x for x in pt if x not in t]
                        s.cl.append([-g]+[s.G[r-1][srt(tau+[x])] for x in o])
                        s.cl.append([-g]+[s.H[r-1][(v,srt(tau+[x]))] for x in o])
            for (v,T),h in s.H[r].items():
                if r: s.cl.append([-h,s.H[r-1][(v,T)]])
                else:
                    s.hole(h,v,T); b=s.new(); s.B[(v,T)]=b; S=srt(T+(v,))
                    l={i:s.lam(S,i) for i in S}
                    for i in S: s.cl.append([-h,-b,l[i]])
                    s.cl.append([-h,b,-l[v]]); s.cl.append([-h,b]+[l[i] for i in T])
                    for i,j in comb(T,2): s.cl.append([-h,b,-l[i],-l[j]])
                    if s.parity:
                        for z in range(s.n,s.N): s.parrule([-h,-b],z,T,-1); s.parrule([-h,b],z,T,1)
                if r:
                    for w in T:
                        sg=[i for i in T if i!=w]; o=[y for y in pt if y not in T and y!=v]
                        s.cl.append([-h,s.G[r-1][srt(sg+[v])]]+[s.H[r-1][(v,srt(sg+[y]))] for y in o])
    def ufacets(s):
        # F[t] <-> t is a surface tetrahedron of the small shape (all n+nz corners)
        s.F={}
        for t in comb(range(s.N),4):
            o=[e for e in range(s.N) if e not in t]; a,b=s.new(),s.new()
            for sg,x in((1,a),(-1,b)):
                L=[sg*s.side(t,e) for e in o]
                for l in L: s.cl.append([-x,l])
                s.cl.append([x]+[-l for l in L])
            f=s.new(); s.cl+= [[-f,a,b],[f,-a],[f,-b]]; s.F[t]=f
    def edges_rule(s):
        # no new edge inside a hole: for a hole tetrahedron T at v every edge xy of T makes a surface triangle vxy
        for (v,T),h in s.H[0].items():
            for x,y in comb(T,2):
                tri=(v,x,y); s.cl.append([-h]+[s.F[tuple(sorted(tri+(e,)))] for e in range(s.N) if e not in tri])
    def all_edges(s):
        for p in comb(range(s.N),2):
            s.cl.append([s.F[tuple(sorted(p+q))] for q in comb([e for e in range(s.N) if e not in p],2)])
    def solve(s,extra=(),limit=None):
        t=time.time()
        with Solver('cadical153',bootstrap_with=s.cl) as S:
            for c in extra: S.add_clause(c)
            r=S.solve(); m=set(S.get_model()) if r else None
        return r,m,time.time()-t
def show(p,m,R):
    out=[]
    for r in range(R,-1,-1):
        g=[t for t,x in p.G[r].items() if x in m]; h=[(v,T,'5+' if p.B[(v,T)] in m else '1+') for (v,T),x in p.H[r].items() if x in m]
        out.append((r,len(g),len(h)))
    return out
if __name__=='__main__':
    # usage: patch.py radius mode n+nz ...   mode: 0 basic, 1 edges rule, 2 edges rule + all edges of the small shape
    R=int(sys.argv[1]); mode=int(sys.argv[2])
    for a in sys.argv[3:]:
        n,nz=map(int,a.split('+')); p=Patch(n,nz); p.build(R)
        if mode: p.ufacets(); p.edges_rule()
        if mode==2: p.all_edges()
        r,m,t=p.solve([[p.G[R][(0,1,2,3)]]])
        print('mode',mode,'radius',R,'corners',n,'+',nz,'SAT' if r else 'UNSAT',round(t,1),'s',show(p,m,R) if r else '',flush=True)
