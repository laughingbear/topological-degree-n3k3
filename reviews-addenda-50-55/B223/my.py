# own sign program of B223, written from RULES.md only. Points: ring corners 0..n-1, p=n, q=n+1, (g = n+2 in parity mode), r = one more, any other corner.
import itertools as it, sys, time, random
from pysat.solvers import Solver
C=it.combinations; CAP=60
def inv(L): return sum(1 for a in range(len(L)) for b in range(a+1,len(L)) if L[a]>L[b])
class Vars:
    def __init__(s): s.n=0; s.m={}
    def v(s,k):
        if k not in s.m: s.n+=1; s.m[k]=s.n
        return s.m[k]
    def lit(s,kind,L):  # signed literal of chi ('c') or det ('d') of an ordered list
        S=tuple(sorted(L)); return s.v((kind,S))*(-1)**inv(L)
NOTALLEQ=[t for t in it.product((0,1),repeat=6)]
def gp(V,kind,r,pts,need=None):   # three-term relations (a1)
    out=[]
    for A in C(pts,r-2):
        rest=[x for x in pts if x not in A]
        for a,b,c,d in C(rest,4):
            if need is not None and need not in A and need not in (a,b,c,d): continue
            P=[(V.lit(kind,A+(a,b)),V.lit(kind,A+(c,d)),1),(V.lit(kind,A+(a,c)),V.lit(kind,A+(b,d)),-1),(V.lit(kind,A+(a,d)),V.lit(kind,A+(b,c)),1)]
            for want in (1,-1):       # forbid all three products = want
                for s1,s2,s3 in it.product((1,-1),repeat=3):
                    cl=[]
                    for (x,y,e),s in zip(P,(s1,s2,s3)): cl+=[-s*x, -(want*e*s)*y]
                    out.append(cl)
    return out
def split33(V,pts,need=None):         # (a2)
    out=[]
    for S in C(pts,6):
        if need is not None and need not in S: continue
        m=[(-1)**i*V.lit('c',S[:i]+S[i+1:]) for i in range(6)]
        for t in C(range(6),4):       # no four of the same sign
            out.append([m[i] for i in t]); out.append([-m[i] for i in t])
    return out
def side(V,T,w): return V.lit('c',(w,)+tuple(sorted(T)))
class Model:
    def __init__(s,n,par=False):
        s.n=n; s.p,s.q=n,n+1; s.par=par; s.named=list(range(n+2)); s.pts=s.named+([n+2] if par else []); s.g=n+2 if par else None; s.r=n+3
        s.V=Vars(); V=s.V; s.F=[]; s.facts=[]
        for S in C(s.pts,5): V.v(('c',S))
        for S in C(s.pts,4): V.v(('d',S))
        s.F+=gp(V,'c',5,s.pts)+gp(V,'d',4,s.pts)+split33(V,s.pts)
        for S in C(s.pts,5):          # lambda_i = chi(S)(-1)^i det(S-s_i)
            for i in range(5):
                l=V.v(('l',S,S[i])); x=V.lit('c',S); y=(-1)**i*V.lit('d',S[:i]+S[i+1:])
                s.F+=[[-l,x,-y],[-l,-x,y],[l,x,y],[l,-x,-y]]
        for t in C(range(n),3): s.F.append([V.lit('c',(s.p,s.q)+t)])   # circular order, mirror image fixed
        s.R=[]                        # clauses about r (every other corner)
    def lam(s,S,x): return s.V.v(('l',tuple(sorted(S)),x))
    def inside(s,T,B):                # e such that lit side(T,w)*e means w is NOT beyond; returned as reference literal
        if B: return -side(s.V,T,min(B))
        return side(s.V,T,next(w for w in s.named if w not in T))
    def same(s,a,b,cond=()): c=[-x for x in cond]; return [c+[-a,b],c+[a,-b]]
    def rule(s,T,B,kind='*',u=None):     # clauses of the sign rule for (T,B), |B| known
        T=tuple(sorted(T)); out=[]
        if not B:
            w=next(w for w in s.named if w not in T); return [[s.lam(T+(w,),w)]]
        for v in B:
            S=tuple(sorted(T+(v,))); L=[s.lam(S,x) for x in S]
            for e in it.product((1,-1),repeat=5):
                pos=[x for x,z in zip(S,e) if z>0]
                if len(B)>=2: ok=len(pos)%2==1
                else:
                    ok=len(pos)==5 or (len(pos)==1 and pos[0]!=v)
                    if kind=='5': ok=len(pos)==5
                    if kind=='X': ok=pos==[u]
                    if kind[:2]=='1:': ok=pos==[int(kind[2:])]
                if not ok: out.append([-z*x for x,z in zip(L,e)])
        return out
    def prod(s,T,z):
        S=tuple(sorted(tuple(T)+(z,))); L=[s.lam(S,x) for x in S]
        return [[-z1*x for x,z1 in zip(L,e)] for e in it.product((1,-1),repeat=5) if sum(k>0 for k in e)%2==0]
    def fact(s,T,B,kind='*',u=None,sign=True):  # T has exactly B beyond it, true for all corners
        T=tuple(sorted(T)); V=s.V; ref=s.inside(T,B); s.facts.append((T,frozenset(B)))
        for w in s.pts:
            if w in T: continue
            x=side(V,T,w); s.F+=s.same(x,-ref if w in B else ref)
        s.R+=s.same(side(V,T,s.r),ref)
        if sign:
            s.F+=s.rule(T,B,kind,u)
            if s.par: s.F+=s.prod(T,s.g)
    def ends(s,f): return (s.p,s.q) if f=='p' else (s.q,s.p)   # fan p: tetrahedra q+t with only p beyond; returns (beyond, corner)
    def tri(s,f,t,kind='*',hid=False,sign=True):
        b,u=s.ends(f); s.fact(tuple(t)+(u,),{b},kind,u)
        if hid: s.fact(tuple(t)+(b,),set())
    def ring(s,x,y,sign=True): s.fact((s.p,s.q,x,y),set(),sign=sign)
    def node(s,a,b,c,d):
        s.fact((a,b,c,d),{s.p,s.q})
        m={x:(-1)**i for i,x in enumerate(sorted((a,b,c,d,s.p,s.q)))}; S6=sorted((a,b,c,d,s.p,s.q))
        l={x:m[x]*s.V.lit('c',tuple(y for y in S6 if y!=x)) for x in S6}
        # ac side in fan q <=> split {a,c,p}|{b,d,q}
        s.F+=s.same(l[a],l[s.p])+s.same(l[a],l[c])+s.same(l[b],l[s.q])+s.same(l[b],l[d])+s.same(l[a],-l[b])
    # ---------- search with learned statements "nobody else beyond T"
    def solve(s,limit=1e9,log=False,use_ring=()):
        V=s.V; named=s.named
        R=gp(V,'c',5,named+[s.r],need=s.r)+split33(V,named+[s.r],need=s.r)+s.R
        for S in C(range(s.n),2): pass     # no circular order for r
        cand=[]
        known={T for T,B in s.facts}
        for T in C(named,4):
            if T in known: continue
            for e in (1,-1): cand.append((T,e))
        t0=time.time(); s.learn=[]; s.cores=[]; S=Solver('cadical153',bootstrap_with=s.F); Q=Solver('minisat22',bootstrap_with=R)
        chiv=[V.v(('c',X)) for X in C(named,5)]; its=0
        while True:
            its+=1
            if not S.solve(): s.info=(its,len(s.learn),time.time()-t0); return False
            if time.time()-t0>limit: s.info=(its,len(s.learn),time.time()-t0); return None
            M=S.get_model(); val=lambda x:(M[abs(x)-1]>0)==(x>0)
            ass=[x if val(x) else -x for x in chiv]; new=0
            order=cand[:]; random.Random(its).shuffle(order)
            for T,e in order:
                if new>=CAP: break
                B=[w for w in named if w not in T and val(e*side(V,T,w))]
                U=set(T)|set(B)
                if s.p not in U and s.q not in U: continue           # boundedly many edges per statement
                if not B and s.p in T and s.q in T: continue         # ring sides only where told (P2')
                cl=s.rule(T,B)
                if s.par: cl=cl+s.prod(T,s.g)+[[-e*side(V,T,s.g)]]
                bad=[c for c in cl if not any(val(x) for x in c)]
                if not bad: continue
                b=e*side(V,T,s.r)
                if Q.solve(assumptions=[b]+ass): continue            # somebody else may be beyond
                core=[x for x in Q.get_core() if x!=b]
                for x in core[:]:
                    c2=[y for y in core if y!=x]
                    if x in core and not Q.solve(assumptions=[b]+c2): core=[y for y in Q.get_core() if y!=b]
                s.cores.append((core,b)); cond=set(core)|{side(V,T,w)*(e if w in B else -e) for w in named if w not in T}
                for c in cl: K=[-x for x in cond]+c; S.add_clause(K); s.learn.append(K)
                new+=1
            if not new: s.model=M; s.info=(its,len(s.learn),time.time()-t0); return True
            if log: print(its,new,len(s.learn),round(time.time()-t0,1),flush=True)
def readpat(f):
    out=[]; cur=None
    for l in open(f):
        w=l.split()
        if not w: continue
        if w[0]=='pattern': cur={'id':int(w[1]),'obj':[],'told':[]}; out.append(cur)
        elif w[0]=='nodes': cur['n']=int(w[1]); cur['nodes']=[tuple(map(int,x.split(','))) for x in w[2:]]
        elif w[0]=='told': cur['told']=[tuple(map(int,x.split(','))) for x in w[1:]]
        elif w[0]=='mode': cur['mode']=w[1]
        else: cur['obj'].append(w)
    return out
def build(P,par=None):
    m=Model(P['n'],P['mode']=='par' if par is None else par); sides=set()
    for a in P['nodes']: m.node(*a)
    tris=[]
    for w in P['obj']:
        if w[0]=='T': t=tuple(map(int,w[2:5])); m.tri(w[1],t,w[5]); tris.append(t)
        elif w[0]=='H': t=tuple(map(int,w[2:5])); m.tri(w[1],t,'*',True); tris.append(t)
        elif w[0]=='M':
            c,l,r=map(int,w[2:5]); t=(c,l,r); m.tri(w[1],t,'*',True); tris.append(t); sides|={frozenset((c,l)),frozenset((c,r))}
        elif w[0]=='S': sides.add(frozenset(map(int,w[1:3])))
        else: raise Exception(w)
    sides|={frozenset(x) for x in P['told']}
    P['p2']=[tuple(x) for x in sides if not any(x<=set(t) for t in tris)]   # must be empty (P2')
    for x in sides: m.ring(*sorted(x))
    return m
if __name__=='__main__':
    Ps=readpat('/home/claude/gap1/B220/work/final137.pat')
    for i in map(int,sys.argv[1:]):
        P=Ps[i]; m=build(P); r=m.solve(600)
        print(i,'nodes',len(P['nodes']),'corners',P['n'],P['mode'],'P2 violated' if P['p2'] else 'P2 ok',{True:'POSSIBLE',False:'IMPOSSIBLE',None:'open'}[r],m.info,flush=True)
