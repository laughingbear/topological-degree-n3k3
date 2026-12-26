# cheapest set of broken rules for ONE complete clean star (all ring corners named). Points 0=p,1=q,2..k+1 ring.
# share table: SH[(L,cp,cq)] with cp,cq in 'v','B','T','O' (role of the ends for the pair (T,v)); L=level (number of corners beyond T on v's side)
import itertools,sys,time
from itertools import combinations
from pysat.solvers import Solver
from pysat.examples.rc2 import RC2,RC2Stratified
from pysat.formula import WCNF
import sat
from sat import gp,split33,psign,Lits
class CapRC2(RC2):
    cap=None
    def process_core(self):
        super().process_core()
        if self.cap is not None and self.cost>self.cap: self.interrupted=True
class Star:
    def __init__(s,k,st):
        """st=(fan at p, fan at q), triangles (t,kind,inner,hidden) ; fan at p = hole tetrahedra q+t, beyond p"""
        s.k=k; s.st=st; L=s.L=Lits(); s.nm=list(range(k+2)); s.r=k+2
        u=lambda t:tuple(x+2 for x in t)
        F={}
        for i in range(k): F[tuple(sorted((0,1,i+2,(i+1)%k+2)))]=()
        s.inner=[]; s.kinds=[]
        for e,l in enumerate(st):
            for t,kd,ins,h in l:
                t=u(t); F[tuple(sorted((1-e,)+t))]=(e,)
                s.kinds.append((e,t,kd))
                if h: F[tuple(sorted((e,)+t))]=()
                else: s.inner.append(tuple(sorted((e,)+t)))
        s.tets=ball(st,k) or []
        for T in s.tets: F[tuple(sorted(u(T)))]=(0,1)
        s.F=F
        s.r_cl=s.geom(s.nm+[s.r],s.r)
        C=s.geom(s.nm)
        for t in combinations(s.nm[2:],3): C.append([L.chi(0,1,*t)])
        s.geo=list(C)
        C+=gp(L.s,s.nm,4)
        for T,B in F.items():
            ref=[x for x in s.nm if x not in T and x not in B]
            for sg in(1,-1):
                if B: C.append([-sg*L.chi(*T,B[0]),L.N(T,sg)])
                elif ref: C.append([sg*L.chi(*T,ref[0]),L.N(T,sg)])
        for e,t,kd in s.kinds:
            T=(1-e,)+t; five=(e,)+T; pos={'5':five,'X':(1-e,)}.get(kd) or (int(kd[2:])+2,)
            for x in five:
                Fc=[y for y in five if y!=x]; a=L.s(*Fc); b=L.chi(*Fc,x)
                C+=[[a,b],[-a,-b]] if x in pos else [[a,-b],[-a,b]]
        # inner hidden faces are not in the surface
        for T in s.inner:
            for sg in(1,-1): C.append([-L.N(T,sg)]+[sg*L.chi(*T,v) for v in s.nm if v not in T])
        for T in combinations(s.nm,4): C.append([-L.N(T,1),-L.N(T,-1)])
        s.hard=C; s.learned=[]; s.soft={}
    geom=sat.Model.geom
    def even(s,S):
        """variable: true if number of positive faces of the five-set S is even"""
        L=s.L; key=('E',S)
        new=key not in L.V.d; v=L.V(key)
        if new:
            # product over i of face signs = prod(-1)^i * g^5 * prod chi ; sign(face i)=(-1)^i g chi_i ; prod of (-1)^i = +1 (0+1+2+3+4=10)
            lits=[L.chi(*S)]+[L.s(*(S[:i]+S[i+1:])) for i in range(5)]
            # number of negative faces odd <=> product = -1 ; five signs: even positives <=> odd negatives
            a=L.V(('Ea',S)); b=L.V(('Eb',S))
            def xor3(o,x,y,z): # o = product sign: o true iff product + (true=+)
                for e in itertools.product((1,-1),repeat=3):
                    pr=e[0]*e[1]*e[2]; s.hard.append([-e[0]*x,-e[1]*y,-e[2]*z,pr*o])
            xor3(a,*lits[:3]); xor3(b,*lits[3:])
            # mu_x=-s(F)chi(F;x): product of the five mu = -(a*b); even number of positives <=> product of mu is + ... (5 signs: even positives <=> odd negatives <=> product -) <=> a*b=+
            s.hard+= [[-a,-b,v],[a,b,v],[-a,b,-v],[a,-b,-v]]
        return v
    def prices(s,SH,NEG,ODD,scale=10**6,Lmax=8):
        """soft clauses. NEG[(cp,cq)] price share of a negative surface tetrahedron; ODD[(cp,cq)] of a level-1 pair of odd not clean pattern"""
        L=s.L; nm=s.nm; soft=[]
        for T in combinations(nm,4):
            oth=[v for v in nm if v not in T]
            rp,rq=('T' if 0 in T else None),('T' if 1 in T else None)
            for sg in(1,-1):
                N=L.N(T,sg); b={v:sg*L.chi(*T,v) for v in oth}
                c=(rp or 'O')+(rq or 'O')
                w=NEG.get(c,0)
                if w: soft.append(((-N,sg*L.s(*T))+tuple(b.values()),w,('neg',c)))
                # counters: cnt>=j for j=2..: aux
                m=len(oth)
                ge={}
                for j in range(2,min(m,Lmax)+1): ge[j]=L.V(('ge',T,sg,j))
                for j in ge:
                    for X in combinations(oth,m-j+1): s.hard.append([-ge[j]]+[b[v] for v in X])
                for v in oth:
                    if 0 not in T and 1 not in T and v>1 and False: continue
                    E=s.even(tuple(sorted(T+(v,))))
                    cp=rp or ('v' if v==0 else None); cq=rq or ('v' if v==1 else None)
                    for a in ((cp,) if cp else ('B','O')):
                        for d in ((cq,) if cq else ('B','O')):
                            if a=='O' and d=='O': continue
                            side=[]
                            if cp is None: side.append(-b[0] if a=='B' else b[0])
                            if cq is None: side.append(-b[1] if d=='B' else b[1])
                            for j in range(1,min(m,Lmax)+1):
                                w=SH.get((j,a+d),0)-(SH.get((j+1,a+d),0) if j<min(m,Lmax) else 0)
                                if w<=0: continue
                                soft.append(((-N,-b[v],-E)+tuple(side)+((ge[j+1],) if j+1 in ge else ()),w,((j,a+d),)))
        s.softs=soft; s.scale=scale
    def solve(s,tmax=300,verbose=False,cap=None):
        L=s.L; t0=time.time()
        W=WCNF()
        for c in s.hard: W.append(list(c))
        for c in s.learned: W.append(c)
        for c,w,_ in s.softs: 
            iw=int(round(w*s.scale))
            if iw: W.append(list(c),weight=iw)
        R=Solver(name='glucose4',bootstrap_with=s.r_cl)
        named5=[L.V(('c',f)) for f in combinations(s.nm,5)]
        r2=CapRC2(W,solver='g4',adapt=True,exhaust=True,minz=False); r2.cap=None if cap is None else int(cap*s.scale)
        rounds=0; best=None
        try:
            while True:
                rounds+=1
                m=r2.compute()
                if m is None: return ('LB',r2.cost/s.scale) if r2.interrupted else None
                val=lambda l:(m[abs(l)-1]>0)==(l>0)
                A=[x if val(x) else -x for x in named5]; new=0
                for T in combinations(s.nm,4):
                    for sg in(1,-1):
                        N=L.N(T,sg)
                        if val(N): continue
                        # would it matter?
                        if not s.matters(T,sg,val): continue
                        tgt=sg*L.chi(*T,s.r)
                        if R.solve(assumptions=A+[tgt]): continue
                        if not R.get_core() and not R.solve(): return None
                        core=[x for x in R.get_core() or [] if x!=tgt]; i=0
                        while i<len(core):
                            c2=core[:i]+core[i+1:]
                            if R.solve(assumptions=c2+[tgt]): i+=1
                            else:
                                kk=set(R.get_core()); core=[x for x in c2 if x in kk]
                        cl=[-x for x in core]+[N]; s.learned.append(cl); r2.add_clause(cl); new+=1
                        if new>=40: break
                    if new>=40: break
                if verbose: print(' round',rounds,'cost',r2.cost/s.scale,'new',new,'%.1f'%(time.time()-t0),flush=True)
                s.lower=r2.cost/s.scale
                if not new:
                    s.model=m; s.val=val; return r2.cost/s.scale
                if time.time()-t0>tmax: return ('LB',r2.cost/s.scale)
        finally:
            s.rounds=rounds; s.time=time.time()-t0; r2.delete(); R.delete()
    def matters(s,T,sg,val):
        L=s.L; N=L.N(T,sg)
        if not hasattr(s,'idx') or s.idx_n!=len(s.softs):
            s.idx={}; s.idx_n=len(s.softs)
            for c,w,t in s.softs: s.idx.setdefault(-c[0],[]).append(c)
            for T2 in s.inner:
                for g in(1,-1): s.idx.setdefault(L.N(T2,g),[]).append([-L.N(T2,g)]+[g*L.chi(*T2,v) for v in s.nm if v not in T2])
        for c in s.idx.get(N,()):
            if not any(val(l) for l in c[1:]): return True
        return val(L.N(T,-sg))
    def broken(s):
        out={}
        for c,w,t in s.softs:
            if not any(s.val(l) for l in c): out[t]=out.get(t,0)+1
        return out
    def broken_full(s):
        """list of broken pairs (T,v,level,cat) and negative surface tetrahedra in the model"""
        L=s.L; res=[]
        for T in combinations(s.nm,4):
            for sg in(1,-1):
                if not s.val(L.N(T,sg)): continue
                B=[v for v in s.nm if v not in T and s.val(sg*L.chi(*T,v))]
                role=lambda x:'T' if x in T else 'B' if x in B else 'O'
                if not B and not s.val(sg*L.s(*T)): res.append(('neg',T,role(0)+role(1)))
                for v in B:
                    S=tuple(sorted(T+(v,)))
                    if s.val(s.even(S)):
                        cat=''.join('v' if x==v else role(x) for x in(0,1)); res.append((len(B),cat,T,v))
        return res
def ball(st,k):
    """tetrahedra abcd with ac side of one fan, bd of the other, from the two fans: peel ears"""
    A=[frozenset(t) for t,*_ in st[0]]; B=[frozenset(t) for t,*_ in st[1]]
    # flip path: tree of tetrahedra whose border is A+B
    from functools import lru_cache
    tri=set(A)|set(B); need=dict.fromkeys(tri,1); T=[]
    import itertools
    allt=[t for t in combinations(range(k),4)]
    dA=diag(A,k); dB=diag(B,k)
    good=[t for t in allt if (((t[0],t[2]) in dA and (t[1],t[3]) in dB) or ((t[0],t[2]) in dB and (t[1],t[3]) in dA))]
    # exact cover: k-3 tets, each border triangle in exactly one, others 0 or 2
    sol=[]
    def rec(open_,used):
        if sol: return
        if not open_:
            if len(used)==k-3: sol.append(list(used))
            return
        f=min(open_,key=lambda x:sorted(x))
        for t in good:
            ft=frozenset(t)
            if f<ft and t not in used and len(used)<k-3:
                o2=set(open_)
                for x in combinations(t,3):
                    x=frozenset(x)
                    if x in o2: o2.remove(x)
                    else: o2.add(x)
                rec(o2,used+[t])
    rec(set(A)|set(B),[])
    return sol[0] if sol else None
def diag(F,k):
    return {(a,b) for t in F for a,b in combinations(sorted(t),2) if (b-a)%k not in(1,k-1)}
def counts(L):
    """largest number of edges xy for one pair (T,v) of level L in each role (ordered role string for unordered pair)"""
    b=L-1
    return {'vB':b,'vT':4,'BB':b*(b-1)//2,'BT':4*b,'TT':6,'vO':2,'BO':2*b,'TO':8}
def table(raw):
    """raw[(L,role)] -> symmetric table for (cp,cq)"""
    S={}
    for (L,r),w in raw.items(): S[(L,r)]=w; S[(L,r[::-1])]=w
    return S
def flush(): return None
def uniform(Lmax=8):
    raw={}
    for L in range(1,Lmax+1):
        pi=1.5*24/(L*(L+1)*(L+2)*(L+3)*(L+4)); c=counts(L); n=sum(c.values())
        for r in c: raw[(L,r)]=pi/n
    return raw
if __name__=='__main__':
    import stars,collections
    k=int(sys.argv[1]); SH=table(uniform())
    NEG={'TT':.1,'TO':.1,'OT':.1}; ODD={}
    res=collections.defaultdict(list)
    S=stars.allstars(k)
    if len(sys.argv)>2: S=S[::int(sys.argv[2])]
    for st in S:
        if ball(st,k) is None: res['noball'].append(0); continue
        X=Star(k,st); X.prices(SH,NEG,ODD); c=X.solve(120)
        res[stars.features(st)].append(c); print(stars.features(st),c,X.rounds,'%.1fs'%X.time,flush() or X.broken_full() if isinstance(c,float) and c>0 else '',flush=True)
