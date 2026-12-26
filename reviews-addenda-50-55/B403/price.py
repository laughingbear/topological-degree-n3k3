# own encoding of (P-price). corners: p=0,q=1, ring i -> i+2, extra corner e = last (only in E solver)
import sys,itertools,time,json
from itertools import combinations as C
from pysat.solvers import Solver
from pysat.card import CardEnc
from parse import load
def psign(t):
    s=1;t=list(t)
    for i in range(len(t)):
        for j in range(i): 
            if t[j]>t[i]: s=-s
    return s
class Vars:
    def __init__(s): s.n=0; s.d={}
    def new(s): s.n+=1; return s.n
    def v(s,key):
        if key not in s.d: s.d[key]=s.new()
        return s.d[key]
class Pat:
    def __init__(s,P,useV=True,rho=None):
        s.P=P; s.n=P['n']; s.N=s.n+2; s.V=Vars(); s.useV=useV; s.rho=rho or P['rho']; s.build()
    def g(s,*t): # literal: true iff g(t)=+1
        return s.V.v(('g',tuple(sorted(t))))*psign(t)
    def chi(s,*t): return s.V.v(('c',tuple(sorted(t))))*psign(t)
    def G(s,corn,must=None):
        cl=[]
        for S in C(corn,6):
            if must is not None and must not in S: continue
            L=[(1 if i%2==0 else -1)*s.g(*(S[:i]+S[i+1:])) for i in range(6)]
            for q in C(L,4): cl.append(list(q)); cl.append([-x for x in q])
        for A in C(corn,3):
            R=[x for x in corn if x not in A]
            for D in C(R,4):
                if must is not None and must not in A and must not in D: continue
                d,e,f,h=D
                prods=[((d,e),(f,h),1),((d,f),(e,h),-1),((d,h),(e,f),1)]
                s.notallequal([(s.g(*A,*x),s.g(*A,*y),sg) for x,y,sg in prods],cl)
        return cl
    def notallequal(s,pr,cl):
        # pr: list of (lit,lit,sign): value = lit*lit*sign ; not all equal
        for tgt in (1,-1):
            opts=[]
            for a,b,sg in pr:
                w=tgt*sg
                opts.append([(a,b),(-a,-b)] if w==1 else [(a,-b),(-a,b)])
            for c in itertools.product(*opts): cl.append([-x for t in c for x in t])
    def oneside(s,T,plus,all_):
        """clauses: beyond T exactly the set plus, with others opposite; returned as list of literal-equalities (a,b,eq)"""
    def rel(s,T,x,y): # pair of literals; same side iff equal
        return s.g(*T,x),s.g(*T,y)
    def build(s):
        P=s.P;n=s.n;p,q=0,1;ring=list(range(2,n+2));e=n+2;s.e=e
        named=list(range(n+2));s.named=named
        hard=[];hardE=[]
        def eq(cl,a,b,same):
            if same: cl+= [[a,-b],[-a,b]]
            else: cl+= [[a,b],[-a,-b]]
        for a,b,c in C(ring,3): hard.append([s.g(p,q,a,b,c)])
        s.exact=set() # known facts (T,B)
        def fact(T,B):
            s.exact.add((tuple(sorted(T)),tuple(sorted(B))))
            out=[x for x in named if x not in T and x not in B]
            ref=out[0] if out else None
            allx=[(x,True) for x in B]+[(x,False) for x in out]
            x0,b0=allx[0]
            for x,b in allx[1:]: eq(hard,*s.rel(T,x0,x),b==b0)
            eq(hardE,*s.rel(T,x0,e),not b0)
        for a,b,c,d in P['T']:
            a,b,c,d=(x+2 for x in(a,b,c,d))
            t=(a,b,c,d); r=[(x-a)%n for x in t]
            hard.append([s.g(p,a,b,c,d)]);hard.append([s.g(q,a,b,c,d)])
            fact(t,(p,q))
        ringsides=set(P['ring'])
        sd={'p':set(),'q':set()}
        for f,t,k,su in P['tri']:
            for x in C(t,2): sd[f].add(frozenset(x))
        ringsides|=sd['p']&sd['q'];s.ringsides=ringsides
        for r in ringsides:
            a,b=sorted(r); assert b-a==1 or(a==0 and b==n-1),(P['id'],r)
            fact((p,q,a+2,b+2),())
        s.listed={}
        chi=[]
        for f,t,k,su in P['tri']:
            t2=tuple(sorted(x+2 for x in t)); own,oth=(p,q) if f=='p' else (q,p)
            fact((oth,)+t2,(own,))
            if su: fact((own,)+t2,())
            # kinds. signs
            S=(own,oth)+t2; lam=[s.lam(S,i) for i in range(5)] # lam[i]: face opposite S[i]
            allowed=[]
            if k in('*','5'): allowed.append((1,1,1,1,1))
            if k in('*','X'): allowed.append(tuple(1 if i==1 else -1 for i in range(5)))
            for i in range(3):
                if (k=='*') or (k.startswith('1:') and int(k[2:])+2==t2[i]):
                    allowed.append(tuple(1 if j==i+2 else -1 for j in range(5)))
            s.allow(chi,[],lam,allowed)
            if su: chi.append([lam[1]])        # own+t in the surface, listed clean -> positive
            for x,y in C(t,2):
                if frozenset((x,y)) in ringsides:
                    z=[i for i in range(3) if t2[i] not in(x+2,y+2)][0]; chi.append([lam[z+2]])
        s.hard=hard;s.hardE=hardE
        # relations
        cl=s.G(named); s.gcl=cl
        clE=s.G(named+[e],must=e); s.gclE=clE
        vv=[]
        if s.useV:
            for A in C(named,2):
                R=[x for x in named if x not in A]
                for D in C(R,4):
                    c,d,ee,f=D
                    s.notallequal([(s.chi(*A,*x),s.chi(*A,*y),sg) for x,y,sg in [((c,d),(ee,f),1),((c,ee),(d,f),-1),((c,f),(d,ee),1)]],vv)
        s.vv=vv;s.chicl=chi
        # candidate facts
        cand=[]
        for own,oth in((p,q),(q,p)):
            for R in C(ring,3):
                T=(own,)+R
                cand.append(('F0',T,()))
                cand.append(('FAN',T,(oth,)))  # fan triangle at oth
                for c in ring:
                    if c not in R: cand.append(('F1',T,(c,)))
        Ws=set(tuple(sorted(x+2 for x in t)) for t in P['T'])
        for T in C(ring,4):
            for c in ring:
                if c not in T: cand.append(('F3',T,(p,q,c)))
        for T in Ws: cand.append(('F2',T,(p,q)))
        s.cand=cand
        s.br={i:s.V.new() for i,f in enumerate(cand) if f[0] in('F1','F3')}
        s.extra=[]
        if s.rho==1: s.extra=[[-b] for b in s.br.values()]
        else:
            ce=CardEnc.atmost(list(s.br.values()),s.rho-1,top_id=s.V.n+0,encoding=1)
            s.extra=ce.clauses; s.V.n=max(s.V.n,ce.nv)
    def lam(s,S,i): # literal for sign of face opposite S[i]
        F=tuple(S[:i]+S[i+1:]) if isinstance(S,tuple) else None
        k=('l',tuple(sorted(S)),S[i])
        if k not in s.V.d:
            v=s.V.v(k); SS=tuple(sorted(S)); j=SS.index(S[i]); gg=s.g(*SS)*(1 if j%2==0 else -1); cc=s.chi(*(SS[:j]+SS[j+1:]))
            # v = gg*cc
            s.pend=getattr(s,'pend',[]); s.pend+= [[-v,gg,-cc],[-v,-gg,cc],[v,gg,cc],[v,-gg,-cc]]
        return s.V.d[k]
    def allow(s,cl,guard,lam,allowed):
        for sg in itertools.product((1,-1),repeat=len(lam)):
            if sg not in allowed: cl.append(guard+[-l*x for l,x in zip(lam,sg)])
    def named_cond(s,T,B,val):
        ref=[]
        out=[x for x in s.named if x not in T and x not in B]
        # value of side: returns list of true g literals if exact else None
        lits=[]
        def lit(x):
            l=s.g(*T,x); return l if val(l) else -l
        sb={ (val(s.g(*T,x))) for x in B}; so={val(s.g(*T,x)) for x in out}
        if len(sb)>1 or len(so)>1 or sb&so: return None
        return [lit(x) for x in B]+[lit(x) for x in out], (not so.pop()) if so else sb.pop()
    def violates(s,f,cv):
        kind,T,B=f
        if kind=='F0':
            x=1-T[0]; S=(x,)+T; return s.sg(S,0)<0
        if kind in('F2','F3'):
            for v in ([B[0],B[1]] if kind=='F2' else [B[2]]):
                S=(v,)+T
                if sum(s.sg(S,i)>0 for i in range(5))%2==0: return True
            return False
        S=(B[0],)+T; l=[s.sg(S,i) for i in range(5)]
        return not(min(l)>0 or (l.count(1)==1 and l[0]<0))
    def sg(s,S,i):
        j=-1 if i%2 else 1
        g=1 if s.val(s.g(*S)) else -1; c=1 if s.val(s.chi(*(S[:i]+S[i+1:]))) else -1
        return j*g*c
    def run(s,verbose=False,tlim=None,log=None):
        t0=time.time()
        # make sure all vars exist
        M=Solver(name='cadical153'); s.main=[]
        def add(c):
            for x in c: M.add_clause(x); s.main.append(x)
        add(s.hard);add(s.gcl);add(s.chicl);add(s.vv);add(s.extra);add(getattr(s,'pend',[])); s.pend=[]
        E=Solver(name='cadical153'); s.Ecl=s.hard+s.gcl+s.hardE+s.gclE
        for c in s.Ecl: E.add_clause(c)
        gkeys=[v for k,v in s.V.d.items() if k[0]=='g' and s.e not in k[1]]
        s.learned=[];it=0;nq=0; notforced=0
        while True:
            it+=1
            if tlim and time.time()-t0>tlim: return 'TIMEOUT',it
            if not M.solve(): return 'UNSAT',it
            m=M.get_model(); ms=set(x for x in m if x>0)
            s.val=lambda l:(l in ms) if l>0 else (-l not in ms)
            asg=[v if s.val(v) else -v for v in gkeys]
            newc=0; tot=0; s.broken=[]
            for i,f in enumerate(s.cand):
                kind,T,B=f
                r=s.named_cond(T,B,s.val)
                if r is None: continue
                if not s.violates(f,None): continue
                lits,side=r
                if (tuple(sorted(T)),tuple(sorted(B))) in s.exact: K=[]
                else:
                    gl=s.g(*T,s.e); gl=gl if side else -gl  # e beyond T
                    nq+=1
                    if E.solve(assumptions=asg+[gl]): continue
                    K=[x for x in E.get_core() if x!=gl]
                    # shrink a little
                    for x in list(K):
                        if len(K)<=1: break
                        K2=[y for y in K if y!=x]
                        if not E.solve(assumptions=K2+[gl]): 
                            co=set(E.get_core()); K=[y for y in K2 if y in co]
                    s.learned.append((i,tuple(K),gl))
                guard=[-x for x in set(K)|set(lits)]
                tot+={'F0':3,'F1':1,'F2':3,'F3':1,'FAN':99}[kind]; s.broken.append((kind,T,B))
                cl=[]
                if kind=='F0':
                    S=(1-T[0],)+T; cl.append(guard+[s.lam(S,0)])
                elif kind=='F2':
                    for v in B:
                        S=(v,)+T; s.allow(cl,guard,[s.lam(S,k) for k in range(5)],ODD)
                elif kind=='F3':
                    S=(B[2],)+T; s.allow(cl,guard+[s.br[i]],[s.lam(S,k) for k in range(5)],ODD)
                else:
                    S=(B[0],)+T; g2=guard+([s.br[i]] if kind=='F1' else [])
                    s.allow(cl,g2,[s.lam(S,k) for k in range(5)],OK51)
                add(s.pend); s.pend=[]; add(cl); 
            if verbose and it%50==0: print(it,tot,len(s.learned),time.time()-t0,flush=True)
            if tot<s.rho: 
                s.modeltot=tot; return 'SAT',it
ODD=[x for x in itertools.product((1,-1),repeat=5) if x.count(1)%2]
OK51=[(1,)*5]+[tuple(1 if j==i else -1 for j in range(5)) for i in range(1,5)]
def recheck(s):
    """second solver: final CNF, and each learned forced fact"""
    G=Solver(name='glucose4',bootstrap_with=s.main); r=G.solve(); G.delete()
    E=Solver(name='glucose4',bootstrap_with=s.Ecl); bad=sum(E.solve(assumptions=list(K)+[gl]) for i,K,gl in s.learned); E.delete()
    return (not r) and bad==0
if __name__=='__main__':
    L=load(); part=int(sys.argv[1]);mod=int(sys.argv[2])
    L.sort(key=lambda P:(P['rho']>1,P['n']))
    for P in L[part::mod]:
        t=time.time();s=Pat(P);r,it=s.run()
        rc=recheck(s) if r=='UNSAT' else None
        print(P['id'],P['n'],P['rho'],r,'it',it,'facts',len(s.learned),'second',rc,'%.1fs'%(time.time()-t),'' if r!='SAT' else (s.modeltot,s.broken),flush=True)
    print('DONE')
