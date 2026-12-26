"""Sign model of P707 sec. 6 with the prices of P881 sec. 5 (reader B401, own code).
Corners: ring corners 0..n-1, p = n, q = n+1, extra corner e = n+2.
Literals: +v means sign +1.   lam(T,x) = g(T,x)*chi(T) = sign of face T in the simplex T+x."""
import itertools as I
from pysat.solvers import Solver
def par(t):
    t=list(t);s=1
    for i in range(len(t)):
        for j in range(i+1,len(t)):
            if t[i]>t[j]: s=-s
    return s
class Pattern:
    def __init__(s): s.id=None;s.n=0;s.nodes=[];s.rho=1;s.obj=[]
def read_patterns(fn):
    P=[];cur=None
    for l in open(fn):
        w=l.split()
        if not w or w[0][0]=='#' or w[0]=='mode': continue
        if w[0]=='pattern': cur=Pattern();cur.id=w[1];P.append(cur)
        elif w[0]=='nodes': cur.n=int(w[1]);cur.nodes=[tuple(map(int,x.split(','))) for x in w[2:]]
        elif w[0]=='rho': cur.rho=int(w[1])
        elif w[0]=='T':
            assert w[1] in 'pq'and len(w)==6; cur.obj.append(('T',w[1],tuple(map(int,w[2:5])),w[5]))
        elif w[0]=='H': assert len(w)==5; cur.obj.append(('H',w[1],tuple(map(int,w[2:5]))))
        elif w[0]=='M': assert len(w)==5; cur.obj.append(('M',w[1],tuple(map(int,w[2:5]))))
        elif w[0]=='S': cur.obj.append(('S',tuple(map(int,w[1:3]))))
        else: raise ValueError(l)
    return P
class Geo:
    """stated facts of a pattern"""
    def __init__(s,pt):
        n=s.n=pt.n;s.p=n;s.q=n+1;s.e=n+2;s.pt=pt
        s.clean={}      # (end,frozenset t) -> kind set
        s.surf=set();s.ringsides=set()
        end={'p':s.p,'q':s.q}
        def add(en,t,k):
            key=(en,frozenset(t));s.clean[key]=s.clean.get(key,ALL(t))&k
        def ALL(t): return frozenset(['5','X']+['1:%d'%c for c in t])
        for o in pt.obj:
            if o[0]=='T': add(end[o[1]],o[2],ALL(o[2]) if o[3]=='*' else frozenset([o[3]]))
            elif o[0]=='H': add(end[o[1]],o[2],frozenset(['5','X']));s.surf.add(frozenset(o[2])|{end[o[1]]})
            elif o[0]=='M':
                add(end[o[1]],o[2],frozenset(['5']));s.surf.add(frozenset(o[2])|{end[o[1]]})
                c,l,r=o[2];s.ringsides|={frozenset((c,l)),frozenset((c,r))}
            else: s.ringsides.add(frozenset(o[1]))
        sp=set(frozenset(x) for (e,t) in s.clean if e==s.p for x in I.combinations(t,2))
        sq=set(frozenset(x) for (e,t) in s.clean if e==s.q for x in I.combinations(t,2))
        s.ringsides|=sp&sq
        s.possides=[x for x in s.ringsides if x in sp or x in sq]  # sign + may be used
    def facts(s):
        """list (T, B): exactly B beyond T, T a sorted tuple"""
        L=[]
        for x in s.surf: L.append((tuple(sorted(x)),()))
        for x in s.ringsides: L.append((tuple(sorted(x|{s.p,s.q})),()))
        for (en,t) in s.clean: L.append((tuple(sorted(t|{s.p+s.q-en})),(en,)))
        for nd in s.pt.nodes: L.append((tuple(sorted(nd)),(s.p,s.q)))
        if Geo.border:
            for en,t in s.forced_border(): L.append((tuple(sorted(t|{s.p+s.q-en})),(en,)))
        return L
    border=False
    def forced_border(s):
        """free faces of nodes that cannot be glued (optional extra, NOT stated in P881 sec. 7): a q-face abc can only be
        glued to a tetrahedron whose p-diagonal is one of its other two sides"""
        F={};diag={'p':set(),'q':set()}
        for a,b,c,d in s.pt.nodes:
            diag['q'].add(frozenset((a,c)));diag['p'].add(frozenset((b,d)))
            for t,k in (((a,b,c),'q'),((a,c,d),'q'),((a,b,d),'p'),((b,c,d),'p')): F.setdefault(frozenset(t),[]).append(k)
        for (e,t) in s.clean:
            for x in I.combinations(t,2):
                x=frozenset(x)
                if x not in s.ringsides: diag['p' if e==s.p else 'q'].add(x)
        out=[]
        for t,k in F.items():
            if len(k)==1:
                k=k[0]
                if all(frozenset(x) in s.ringsides or frozenset(x) in diag[k] for x in I.combinations(t,2)): out.append((s.p if k=='p' else s.q,t))
        return out
class G:
    """variables g on 5-sets of a corner list, clauses G1 G2 G3 and stated facts"""
    def __init__(s,geo,extra):
        s.geo=geo;s.C=list(range(geo.n+2))+([geo.e] if extra else []);s.v={};s.k=0;s.cl=[]
        for t in I.combinations(s.C,5): s.k+=1;s.v[t]=s.k
    def g(s,*t): 
        return par(t)*s.v[tuple(sorted(t))]
    def neq3(s,a,b):  # forbid prod a_i equal for all i ; a,b list of 3 literals each
        for t in (1,-1):
            for u in I.product((1,-1),repeat=3):
                # assignment a_i=u_i, b_i=t*u_i  -> forbid
                s.cl.append([-u[i]*a[i] for i in range(3)]+[-t*u[i]*b[i] for i in range(3)])
    def build(s,only_with=None):
        g=s.g
        for S in I.combinations(s.C,7):
            if only_with is not None and only_with not in S: continue
            for abc in I.combinations(S,3):
                d,e,f,h=[x for x in S if x not in abc]
                s.neq3([g(*abc,d,e),-g(*abc,d,f),g(*abc,d,h)],[g(*abc,f,h),g(*abc,e,h),g(*abc,e,f)])
        for S in I.combinations(s.C,6):
            if only_with is not None and only_with not in S: continue
            L=[(-1)**i*g(*[S[j] for j in range(6) if j!=i]) for i in range(6)]
            for F in I.combinations(L,4): s.cl.append(list(F));s.cl.append([-x for x in F])
        ge=s.geo
        if only_with is None:
            for c in I.combinations(range(ge.n),3): s.cl.append([g(ge.p,ge.q,*c)])
            for a,b,c,d in ge.pt.nodes:   # Radon {a,c,p},{b,d,q}: q and d on different sides of p a b c
                x,y=g(ge.p,a,b,c,ge.q),g(ge.p,a,b,c,d);s.cl+=[[x,y],[-x,-y]]
        for T,B in ge.facts():
            oth=[x for x in s.C if x not in T];ref=oth[0]
            if only_with is None:
                for x in oth[1:]:
                    a,b=g(*T,ref),g(*T,x)
                    if (ref in B)!=(x in B): b=-b
                    s.cl+=[[a,-b],[-a,b]]
            else:
                x=only_with;a,b=g(*T,ref),g(*T,x)
                if (ref in B): b=-b
                s.cl+=[[a,-b],[-a,b]]
class Model:
    fan=True
    def __init__(s,pt,rho=None,name='cadical153'):
        s.pt=pt;s.rho=pt.rho if rho is None else rho;ge=s.ge=Geo(pt);s.N=list(range(ge.n+2))
        A=s.A=G(ge,False);A.build();s.k=A.k;s.chi={}
        for t in I.combinations(s.N,4): s.k+=1;s.chi[t]=s.k
        s.S=Solver(name=name,bootstrap_with=A.cl)
        # witness solver: named g with the SAME numbers? own numbering, map by tuple
        W=s.W=G(ge,True);W.build();s.WS=Solver(name=name,bootstrap_with=W.cl)
        s.U={};s.charge={}
        c=s.ch
        for S in I.combinations(s.N,6):
            for ab in I.combinations(S,2):
                C,d,e,f=[x for x in S if x not in ab]
                Lc=[];
                A.cl=[];A.neq3([c(*ab,C,d),-c(*ab,C,e),c(*ab,C,f)],[c(*ab,e,f),c(*ab,d,f),c(*ab,d,e)])
                for x in A.cl: s.S.add_clause(x)
        A.cl=[]
        s.kinds();s.priced()
        if s.rho>=2:
            L=list(s.charge.values())
            for F in I.combinations(L,s.rho) if len(L)<25 else []: s.S.add_clause([-x for x in F])
            if len(L)>=25:
                from pysat.card import CardEnc,EncType
                E=CardEnc.atmost(L,s.rho-1,top_id=s.k,encoding=EncType.seqcounter);s.k=max(s.k,E.nv)
                for x in E.clauses: s.S.add_clause(x)
    def new(s): s.k+=1;return s.k
    def ch(s,*t): return par(t)*s.chi[tuple(sorted(t))]
    def lam(s,T,x):
        """aux literal for sign g(T,x)chi(T)"""
        T=tuple(sorted(T));key=(T,x)
        if key not in s.__dict__.setdefault('lm',{}):
            v=s.new();s.lm[key]=v;a,b=s.A.g(*T,x),s.ch(*T)
            for u in (1,-1):
                for w in (1,-1): s.S.add_clause([-u*a,-w*b,u*w*v])
        return s.lm[key]
    def kinds(s):
        ge=s.ge
        for (en,t),K in ge.clean.items():
            o=ge.p+ge.q-en;S=sorted(t|{ge.p,ge.q});vs=[]
            if not K: s.S.add_clause([]) if False else s.S.add_clause([s.k]); 
            for k in K:
                v=s.new();vs.append(v)
                pos=set(S) if k=='5' else {o} if k=='X' else {int(k[2:])}
                for x in S:
                    l=s.lam([y for y in S if y!=x],x);s.S.add_clause([-v,l if x in pos else -l])
            if vs: s.S.add_clause(vs)
            else: z=s.new();s.S.add_clause([z]);s.S.add_clause([-z])
        for xy in ge.possides:
            T=xy|{ge.p,ge.q};x=[y for y in s.N if y not in T][0];s.S.add_clause([s.lam(T,x)])
    def use(s,T,B):
        """literal clause part: returns list of literals, at least one true if (T,B) is NOT usable"""
        T=tuple(sorted(T));oth=[x for x in s.N if x not in T];ref=(B or oth)[0]
        G_=s.A.g
        # side of B = sign of g(T,ref) if B else the opposite
        d=s.new() # d true => usable not
        # E true if all named are on right sides
        E=s.new();cl=[E]
        for x in oth:
            if x==ref: continue
            same=((x in B)==(ref in B)) ;a,b=G_(*T,ref),G_(*T,x)
            if not same: b=-b
            m=s.new() # m => mismatch
            s.S.add_clause([-m,a,b]);s.S.add_clause([-m,-a,-b]);cl.append(m)
        s.S.add_clause(cl)  # E or mismatch
        # E and side sigma and not U_{T,sigma} -> usable
        r=G_(*T,ref)*(1 if B else -1)
        for sg in (1,-1):
            u=s.U.get((T,sg))
            if u is None: u=s.U[(T,sg)]=s.new()
            s.S.add_clause([-E,-sg*r,u,-d])
        return [d]
    def priced(s):
        ge=s.ge;R=range(ge.n);p,q=ge.p,ge.q
        for t in I.combinations(R,3):          # F0
            for o in (p,q):
                T=t+(o,);x=p+q-o
                s.S.add_clause(s.use(T,())+[s.lam(T,x)])
        for C in I.combinations(R,4):
            for o in (p,q):                    # F1
                S=C+(o,);L=[s.lam([y for y in S if y!=x],x) for x in S]
                for c in C:                    # ok => all +, or exactly one + and that not at c (c = the corner beyond)
                    ok=s.new()
                    for u in I.product((1,-1),repeat=5):
                        if not (sum(z>0 for z in u)==5 or (sum(z>0 for z in u)==1 and u[S.index(c)]<0)): s.S.add_clause([-ok]+[-a*b for a,b in zip(u,L)])
                    T=[y for y in S if y!=c];b=s.new();s.charge[('F1',tuple(T),c)]=b
                    s.S.add_clause(s.use(T,(c,))+[ok,b])
            us=s.use(C,(p,q))                  # F2
            for v in (p,q): s.odd(C,v,us)
            for c in R:                        # F3
                if c in C: continue
                b=s.new();s.charge[('F3',C,c)]=b;s.odd(C,c,s.use(C,(p,q,c))+[b])
        if Model.fan:                              # P881 sec. 7 (amended): also unlisted fan triangles t (forced: exactly v beyond o+t) are (5) or (1) at no price
            for t in I.combinations(R,3):
                for v in (p,q):
                    T=t+(p+q-v,);S=tuple(sorted(T+(v,)));L=[s.lam([y for y in S if y!=x],x) for x in S];us=s.use(T,(v,))
                    for u in I.product((1,-1),repeat=5):
                        if not (sum(z>0 for z in u)==5 or (sum(z>0 for z in u)==1 and u[S.index(v)]<0)): s.S.add_clause(us+[-a*b for a,b in zip(u,L)])
        if s.rho==1:
            for b in s.charge.values(): s.S.add_clause([-b])
    def odd(s,C,v,pre):
        S=tuple(C)+(v,);L=[s.lam([y for y in S if y!=x],x) for x in S]
        for u in I.product((1,-1),repeat=5):
            if sum(z>0 for z in u)%2==0: s.S.add_clause(pre+[-a*b for a,b in zip(u,L)])
    def witness(s,m,T,sg):
        """is there a possible further corner on side sg of T, for the named g of model m? None or core of g tuples"""
        ass=[(s.W.v[t] if m[v-1]>0 else -s.W.v[t]) for t,v in s.A.v.items()]
        x=s.W.g(*T,s.ge.e)*sg
        if s.WS.solve(assumptions=ass+[x]): return None
        core=[a for a in s.WS.get_core() if a!=x]
        # shrink once
        if len(core)<=40:
            i=0
            while i<len(core):
                c2=core[:i]+core[i+1:]
                if s.WS.solve(assumptions=c2+[x]): i+=1
                else:
                    k=set(s.WS.get_core());core=[a for a in c2 if a in k]
        return core
    def solve(s,maxit=100000):
        s.it=0;s.lem=0
        inv={s.W.v[t]:v for t,v in s.A.v.items()}
        while True:
            s.it+=1
            if not s.S.solve(): return False
            m=s.S.get_model();bad=0
            for (T,sg),u in s.U.items():
                if m[u-1]>0:
                    c=s.witness(m,T,sg)
                    if c is not None:
                        s.S.add_clause([-u]+[-(inv[abs(a)] if a>0 else -inv[abs(a)]) for a in c]);bad+=1
            s.lem+=bad
            if not bad: s.m=m;return True
    def close(s): s.S.delete();s.WS.delete()
