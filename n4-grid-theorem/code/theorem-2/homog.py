# Homogeneous grids as SAT.  points: ('a',lab),('b',lab),('c',lab), lab in Z^r ; members a_(u-v) b_u c_v
import itertools as I, sys, time, z3
def reduce_labels(pts, r, xs, ys):
    """pts: list of (type,label). delete columns that are a fixed digit pair (x,y); drop repeated columns, keep first appearance"""
    cols=[];seen=set()
    for p in range(r):
        col=tuple(l[p] for _,l in pts)
        if col in seen: continue
        seen.add(col)
        const=any(all((l[p]==x if ty=='b' else l[p]==y if ty=='c' else l[p]==x-y) for ty,l in pts) for x in xs for y in ys)
        if not const: cols.append(col)
    return [(ty,tuple(c[i] for c in cols)) for i,(ty,_) in enumerate(pts)]
def parity(perm):
    s=1;perm=list(perm)
    for i in range(len(perm)):
        while perm[i]!=i:
            j=perm[i];perm[i],perm[j]=perm[j],perm[i];s=-s
    return s
class Homog:
    def __init__(S,pts,r,xs,ys,rank,homog=True):
        S.pts=pts;S.r=r;S.xs=xs;S.ys=ys;S.d=rank;S.h=homog
        S.vars={};S.names=[None];S.cache={};S.clauses=set()
    def chi(S,idx):
        """signed variable of ordered tuple of point indices (distinct)"""
        o=sorted(range(len(idx)),key=lambda i:idx[i]); key=tuple(idx[i] for i in o); s0=parity(o)
        if key not in S.cache:
            P=[S.pts[i] for i in key]
            Q=reduce_labels(P,S.r,S.xs,S.ys) if S.h else P
            oo=sorted(range(len(Q)),key=lambda i:Q[i]); can=tuple(Q[i] for i in oo)
            assert len(set(can))==len(can)
            if can not in S.vars:
                S.names.append(can);S.vars[can]=len(S.names)-1
            S.cache[key]=parity(oo)*S.vars[can]
        return s0*S.cache[key]
    def add(S,lits):
        c=set(lits)
        if any(-l in c for l in c): return
        S.clauses.add(tuple(sorted(c)))
    def notpattern(S,lits):   # forbid all lits true
        S.add([-l for l in lits])
    def GP(S,sub=None):
        n=len(S.pts);R=range(n);seen=set()
        for A in I.combinations(R,S.d-2):
            rest=[x for x in R if x not in A]
            for p,q,r,s in I.combinations(rest,4):
                f=lambda x,y:S.chi(A+(x,y))
                v=(f(p,q),f(r,s),f(p,r),f(q,s),f(p,s),f(q,r))
                # pq.rs - pr.qs + ps.qr = 0
                if v in seen: continue
                seen.add(v)
                a,b,c,d,e,g=v
                # forbid sgn(ab)=-sgn(cd)=sgn(eg) (=+ or -)
                for t in (1,-1):
                    for x in (1,-1):
                        for y in (1,-1):
                            for z in (1,-1):
                                S.notpattern([x*a,x*t*b,y*c,-y*t*d,z*e,z*t*g])
        S.ngp=len(seen)
    def circuit(S,five):
        """literals l_i such that sum_i l_i p_i =0 for the d+1 points (signs)"""
        return [(-1)**i*S.chi(five[:i]+five[i+1:]) for i in range(len(five))]
    def face(S,T):
        """triple T face, rank5: contraction rank 2 is a transitive tournament"""
        R=[x for x in range(len(S.pts)) if x not in T]
        for p,q,r in I.combinations(R,3):
            x,y,z=S.chi(T+(p,q)),S.chi(T+(q,r)),S.chi(T+(r,p))
            S.notpattern([x,y,z]);S.notpattern([-x,-y,-z])
    def free(S,T1,T2):
        """rank 4: two members do not cross"""
        sh=[x for x in T1 if x in T2]; assert len(sh)<=1
        if len(sh)==1:
            a=sh[0]; p=[x for x in T1 if x!=a];q=[x for x in T2 if x!=a]
            f=tuple(p+q)
            l=[(-1)**i*S.chi((a,)+f[:i]+f[i+1:]) for i in range(4)]
            pat=[l[0],l[1],-l[2],-l[3]]
            S.notpattern(pat);S.notpattern([-x for x in pat])
        else:
            six=tuple(T1)+tuple(T2)
            for o in range(6):
                f=six[:o]+six[o+1:]
                l=S.circuit(f)
                pat=[x if f[i] in T1 else -x for i,x in enumerate(l)]
                S.notpattern(pat);S.notpattern([-x for x in pat])
    def dimacs(S,fn,extra=()):
        with open(fn,'w') as F:
            cl=list(S.clauses)+list(extra)
            F.write(f"p cnf {max(len(S.names)-1,max((abs(l) for c in extra for l in c),default=0))} {len(cl)}\n")
            for c in cl: F.write(' '.join(map(str,c))+' 0\n')
def solve(fn,nv,timeout=600):
    s=z3.SolverFor("QF_FD"); s.set("timeout",int(timeout*1000)); s.from_file(fn)
    t=time.time();r=s.check();dt=time.time()-t
    if r==z3.sat:
        m=s.model();val={}
        for d in m.decls():
            val[int(d.name().split('!')[1]) if '!' in d.name() else int(d.name()[1:])]=z3.is_true(m[d])
        return 'sat',val,dt
    return str(r),None,dt
def grid(r,xs,ys,rowfilter=None,colfilter=None):
    B=[u for u in I.product(xs,repeat=r) if rowfilter is None or rowfilter(u)]
    C=[v for v in I.product(ys,repeat=r) if colfilter is None or colfilter(v)]
    A=sorted({tuple(x-y for x,y in zip(u,v)) for u in B for v in C})
    pts=[('a',l) for l in A]+[('b',l) for l in B]+[('c',l) for l in C]
    ix={p:i for i,p in enumerate(pts)}
    mem=[(ix['a',tuple(x-y for x,y in zip(u,v))],ix['b',u],ix['c',v]) for u in B for v in C]
    return pts,mem
