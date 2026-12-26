import sys,time
from itertools import combinations
from pysat.solvers import Solver
def psort(t):
    t=list(t);s=1
    for i in range(1,len(t)):
        j=i
        while j and t[j-1]>t[j]: t[j-1],t[j]=t[j],t[j-1];s=-s;j-=1
    return tuple(t),s
class M:
    """points 0=p 1=q 2..k+1 ring, G=k+2 further corner g, R=k+3 unnamed corner"""
    def __init__(s,word,uselev=99,rules=('i','ii','iii','iv'),withvec=True):
        s.w=word;k=s.k=len(word);s.G=k+2;s.R=k+3;s.var={};s.n=0
        s.ring=list(range(2,k+2));s.star=list(range(k+2));s.pts=list(range(k+3))
        s.uselev=uselev;s.rules=rules
        s.main=Solver(name='cadical153');s.rs=Solver(name='cadical153')
        s.proofcl=[]
        s.build()
    def v(s,key):
        if key not in s.var: s.n+=1;s.var[key]=s.n
        return s.var[key]
    def g(s,t):
        a,e=psort(t);return e*s.v(('g',a))
    def chi(s,t):
        a,e=psort(t);return e*s.v(('c',a))
    def add(s,c): s.main.add_clause(c); s.proofcl.append(list(c))
    def facets(s):
        "surface tetrahedra with a star corner on the inner side"
        k=s.k;r=s.ring;F=[((0,1,r[i],r[(i+1)%k]),r[(i+2)%k]) for i in range(k)]
        for i,m in enumerate(s.w):
            if m=='P': F.append(((0,r[i],r[i-1],r[(i+1)%k]),1))
            if m=='Q': F.append(((1,r[i],r[i-1],r[(i+1)%k]),0))
        return F
    @staticmethod
    def gp(f,A,b,c,d,e):
        X=((f(A+(b,c)),f(A+(d,e))),(-f(A+(b,d)),f(A+(c,e))),(f(A+(b,e)),f(A+(c,d))))
        # forbid all three products + ; forbid all three products -
        for m in range(8):
            for sg in (1,-1):
                cl=[]
                for j,(x,y) in enumerate(X):
                    t=1 if m>>j&1 else -1
                    cl+=[-t*x,-t*sg*y]   # x=t, y=t*sg -> product sg
                yield cl
    def geo(s,P,need,add):
        for S in combinations(P,6):
            if need is not None and need not in S: continue
            L=[(-1)**i*s.g(S[:i]+S[i+1:]) for i in range(6)]
            for q in combinations(L,4): add(list(q));add([-x for x in q])
        for S in combinations(P,7):
            if need is not None and need not in S: continue
            for A in combinations(S,3):
                b,c,d,e=[x for x in S if x not in A]
                for cl in s.gp(s.g,A,b,c,d,e): add(cl)
    def build(s):
        P=s.pts;r=s.ring;fix={}
        # ring orientation and surface tetrahedra: units
        def unit(l): fix[abs(l)]=l>0
        for a,b,c in combinations(r,3): unit(s.g((0,1,a,b,c)))
        val=lambda l: fix.get(abs(l)) if l>0 else (None if fix.get(abs(l)) is None else not fix[abs(l)])
        s.fac=[]
        rfix=[]
        for T,e in s.facets():
            sgn=1 if val(s.g(T+(e,))) else -1
            T0,pe=psort(T);inner=sgn*pe   # g(T0,x)=inner for inner x
            s.fac.append((T0,inner))
            for x in P:
                if x not in T0: unit(inner*s.g(T0+(x,)))
            rfix.append(inner*s.g(T0+(s.R,)))
        s.fix=fix
        def simp(cl):
            o=[]
            for l in cl:
                v=val(l)
                if v is True: return None
                if v is None:o.append(l)
            return o
        def addm(cl):
            c=simp(cl)
            if c is not None: s.add(c)
        for v0,b in fix.items():
            s.add([v0 if b else -v0]); s.rs.add_clause([v0 if b else -v0])
        s.geo(P,None,addm)
        for l in rfix: unit(l); s.rs.add_clause([l])
        def addr(cl):
            c=simp(cl)
            if c is not None: s.rs.add_clause(c)
        s.geo(P+[s.R],s.R,addr)
        for S in combinations(P,6):
            for A in combinations(S,2):
                b,c,d,e=[x for x in S if x not in A]
                for cl in s.gp(s.chi,A,b,c,d,e): s.add(cl)
        # facts
        s.facts=[T for T in combinations(s.star,4) if (0 in T or 1 in T)]
        for T in s.facts:
            for sig in (1,-1): s.rulecl(T,sig)
        for T0,inner in s.fac: s.add([s.N(T0,-inner)])
        # fan theorem: T = one end + three ring corners, only the other end beyond among the star -> only it beyond at all
        for e in (0,1):
            for t in combinations(r,3):
                T=(e,)+t;o=1-e
                for sig in (1,-1):
                    body=[-sig*s.g(T+(o,))]+[sig*s.g(T+(x,)) for x in r if x not in t]
                    s.add(body+[s.N(T,sig)]);s.add(body+[-sig*s.g(T+(s.G,))])
    def N(s,T,sig): return s.v(('N',T,sig))
    def xor(s,lits,pre):
        "pre -> product of lits is +  (even number of false)"
        n=len(lits)
        for m in range(1<<n):
            if bin(m).count('1')%2==1: # m = set of false ones, odd -> forbidden
                s.add(pre+[lits[i] if m>>i&1 else -lits[i] for i in range(n)])
    def rulecl(s,T,sig):
        nn=-s.N(T,sig);oth=[x for x in s.pts if x not in T]
        side={x:sig*s.g(T+(x,)) for x in oth} # true: beyond
        lev=[]
        if s.uselev<99: # only when at most uselev beyond
            assert s.uselev==1
        if 'i' in s.rules: s.add([nn]+[side[x] for x in oth]+[-sig*s.chi(T)])
        for v in oth:
            S,e=psort(T+(v,));G=e*sig # g(S) sign when v beyond
            f=[(-1)**i*G*s.chi(S[:i]+S[i+1:]) for i in range(5)]
            only=[side[x] for x in oth if x!=v]
            if 'ii' in s.rules or 'iii' in s.rules:
                # pattern (5) or (1) at level 1
                for m in range(32):
                    if bin(m).count('1') not in (1,5):
                        s.add([nn,-side[v]]+only+[-f[i] if m>>i&1 else f[i] for i in range(5)])
            if 'iii' in s.rules:
                if s.uselev==99: s.xor(f,[nn,-side[v]])
        if 'iv' in s.rules:
            L=[-sig*s.chi(T)]+[s.chi(T[:i]+(s.G,)+T[i+1:]) for i in range(4)]
            if s.uselev==99: s.xor(L,[nn])
            else:
                s.xor(L,[nn]+[side[x] for x in oth])
                for v in oth: s.xor(L,[nn]+[side[x] for x in oth if x!=v])
    def run(s,limit=600,verb=False):
        t0=time.time();it=0;learned=0;q=0
        gv=[s.var[('g',a)] for a in combinations(s.pts,5)]
        star5=[s.var[('g',a)] for a in combinations(s.star,5)]
        s.learn=[];nov=set()
        while True:
            it+=1
            if not s.main.solve(): return 'IMPOSSIBLE',it,len(s.learn),q,time.time()-t0
            if time.time()-t0>limit: return 'TIMEOUT',it,len(s.learn),q,time.time()-t0
            mod=s.main.get_model();val=lambda l:(mod[abs(l)-1]>0)==(l>0)
            ass=[x if mod[x-1]>0 else -x for x in gv if x not in s.fix]
            chi=lambda t:1 if val(s.chi(t)) else -1
            prog=False;cnt=0
            cand=[]
            for T in s.facts:
                for sig in (1,-1):
                    if val(s.N(T,sig)): continue
                    oth=[x for x in s.pts if x not in T]
                    B=[x for x in oth if val(sig*s.g(T+(x,)))]
                    if s.uselev<99 and len(B)>s.uselev: continue
                    if not s.viol(T,sig,B,chi): continue
                    cand.append((len(B),T,sig))
            cand.sort()
            for _,T,sig in cand:
                q+=1
                rl=sig*s.g(T+(s.R,))
                if s.rs.solve(assumptions=[rl]+ass): continue
                core=[x for x in s.rs.get_core() if x!=rl]
                # shrink
                for rep in range(3):
                    q+=1
                    assert not s.rs.solve(assumptions=[rl]+core[::-1])
                    c2=[x for x in s.rs.get_core() if x!=rl]
                    if len(c2)>=len(core): break
                    core=c2
                i=0
                while i<len(core) and len(core)<=60:
                    c2=core[:i]+core[i+1:];q+=1
                    if s.rs.solve(assumptions=[rl]+c2): i+=1
                    else: core=[x for x in s.rs.get_core() if x!=rl and x in c2]; 
                cl=[-x for x in core]+[s.N(T,sig)]
                s.add(cl);s.learn.append((T,sig,core));prog=True;cnt+=1
                if cnt>=25: break
            if verb: print(it,len(cand),cnt,'%.0f'%(time.time()-t0),flush=True)
            if not prog:
                s.model=mod
                return 'POSSIBLE',it,len(s.learn),q,time.time()-t0
    def viol(s,T,sig,B,chi):
        if 'i' in s.rules and not B and -sig*chi(T)<0: return True
        for v in B:
            S,e=psort(T+(v,));G=e*sig
            np=sum((-1)**i*G*chi(S[:i]+S[i+1:])>0 for i in range(5))
            if len(B)==1 and ('ii' in s.rules or 'iii' in s.rules) and np not in(1,5): return True
            if 'iii' in s.rules and np%2==0: return True
        if 'iv' in s.rules:
            p=-sig*chi(T)
            for i in range(4): p*=chi(T[:i]+(s.G,)+T[i+1:])
            if p<0: return True
        return False
if __name__=='__main__':
    lim=float(sys.argv[1]);lev=int(sys.argv[2])
    rules=('i','ii','iii','iv')
    if len(sys.argv)>4 and sys.argv[4]: rules=tuple(sys.argv[4].split(','))
    for w in sys.argv[3].split(','):
        t=time.time();m=M(w,lev,rules);b=time.time()-t
        print(w,'lev',lev,rules if len(rules)<4 else '',*m.run(lim),'build %.0f'%b,flush=True)
