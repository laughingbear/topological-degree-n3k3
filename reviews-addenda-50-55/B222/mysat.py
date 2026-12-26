# own sign model. points: 0=p 1=q, 2.. = named ring corners in circular order, G = further corner (parity only), R = "somebody else"
import itertools,time
from itertools import combinations as comb, product
from pysat.solvers import Solver
def par(t): return 1 if sum(t[i]>t[j] for i in range(len(t)) for j in range(i+1,len(t)))%2==0 else -1
class M:
    def __init__(s,n,rings,own,parity=False):
        """rings: ring sides (pairs of corners); own: those with a fan triangle on them that belongs to the part"""
        s.n=n; s.nv=0; s.v={}; s.par=parity
        s.nm=list(range(n+2)); s.G=n+2; s.R=n+3; s.A=[];s.B=[]
        s.own={tuple(sorted((0,1,a+2,b+2))) for a,b in own}
        base=s.nm+([s.G] if parity else [])
        s.tok={}                                    # token -> literal
        s.gp(s.A,base,5,s.o); s.six(s.A,base)
        s.gp(s.A,base,4,s.d)
        s.gp(s.B,base+[s.R] if 0 else s.nm+[s.R],5,s.o,s.R); s.six(s.B,s.nm+[s.R],s.R)
        for t in comb(range(2,n+2),3): s.A.append([s.o(0,1,*t)])
        s.ringf=[]
        for a,b in rings: s.fact(tuple(sorted((0,1,a+2,b+2))),(),None)
        s.rules()
    def lit(s,k):
        if k not in s.v: s.nv+=1; s.v[k]=s.nv
        return s.v[k]
    def o(s,*t): return par(t)*s.lit(('o',tuple(sorted(t))))
    def d(s,*t): return par(t)*s.lit(('d',tuple(sorted(t))))
    def E(s,T,z): return s.lit(('E',T,z))          # nobody unnamed on side z of T
    def gp(s,out,pts,r,f,must=None):
        for S in comb(pts,r-2):
            rest=[x for x in pts if x not in S]
            for Q in comb(rest,4):
                if must is not None and must not in S+Q: continue
                a,b,c,d=Q
                p=[f(*S,a,b),f(*S,c,d),f(*S,a,c),f(*S,b,d),f(*S,a,d),f(*S,b,c)]
                for e in product((1,-1),repeat=6):
                    x,y,z=e[0]*e[1],-e[2]*e[3],e[4]*e[5]
                    if x==y==z: out.append([-u*w for u,w in zip(e,p)])
    def six(s,out,pts,must=None):
        # affine dependence of six points: coefficient of the i-th point ~ (-1)^i o(others); three + and three -
        for S in comb(pts,6):
            if must is not None and must not in S: continue
            l=[(1 if i%2==0 else -1)*s.o(*S[:i],*S[i+1:]) for i in range(6)]
            for f in comb(l,4): out.append(list(f)); out.append([-x for x in f])
    def fact(s,T,B,tok):
        """T has exactly B beyond it: conditional on token literal (None = always)"""
        pre=[-tok] if tok else []
        oth=[x for x in s.nm if x not in T and x not in B]
        def same(out,x,y,eq):
            a,b=s.o(*T,x),s.o(*T,y); b=b if eq else -b
            out.append(pre+[-a,b]); out.append(pre+[a,-b])
        full=[*T]
        # relation of each x to a reference: the first of B if any (others opposite), else the first other corner
        ref=B[0] if B else oth[0]
        for x in list(B[1:]): same(s.A,x,ref,True)
        ex=oth if B else oth[1:]
        for x in ex+([s.G] if s.par else []): same(s.A,x,ref,not B)
        same(s.B,s.R,ref,not B)
        for z in (1,-1):
            # side z is the side of B (or the side opposite to all): empty of unnamed corners
            if B: s.A.append(pre+[-z*s.o(*T,ref),s.E(T,z)])
            else: s.A.append(pre+[z*s.o(*T,ref),s.E(T,z)])
    def lam(s,v,T,x):
        """token-free: clauses for 'lambda_x of the simplex v+T is +': returns two literals (a,b), lambda_x = + iff a != b"""
        F=[y for y in (v,)+tuple(T) if y!=x]; return s.d(*F),s.o(*F,x)
    def T(s,k):
        """literal of a token; adds its clauses on first use
        ('K',e,t,kind): t is a triangle of the fan at e (0/1): only e lies beyond (1-e)+t ; kind '*','5','X' or a corner of t
        ('H',e,t): e+t is a surface tetrahedron   ('W',abcd): exactly p,q beyond"""
        if k in s.tok: return s.tok[k]
        s.nv+=1; l=s.tok[k]=s.nv; nA,nB=len(s.A),len(s.B)
        if k[0]=='W': s.fact(tuple(x+2 for x in k[1]),(0,1),l)
        else:
            e,t=k[1],tuple(x+2 for x in k[2])
            if k[0]=='H': s.fact(tuple(sorted((e,)+t)),(),l)
            else:
                T=tuple(sorted((1-e,)+t)); s.fact(T,(e,),l)
                if k[3]!='*':
                    pos={'5':(e,)+T,'X':(1-e,)}.get(k[3]) or (k[3]+2,)
                    for x in (e,)+T:
                        a,b=s.lam(e,T,x)
                        for c in ([[a,b],[-a,-b]] if x in pos else [[a,-b],[-a,b]]): s.A.append([-l]+c)
        if hasattr(s,'S1'):
            for c in s.A[nA:]: s.S1.add_clause(c)
            for c in s.B[nB:]: s.S2.add_clause(c)
        return l
    def rules(s):
        s.rl={}
        for T in comb(s.nm,4):
            for z in (1,-1):
                C=[]; e=s.E(T,z); oth=[v for v in s.nm if v not in T]; bey={v:z*s.o(*T,v) for v in oth}
                ends=len({0,1}&set(T)); posT=z*s.d(*T)                 # T positive as a face seen from side z
                twoends=ends==2 and T not in s.own
                if ends and not twoends: C.append([-e]+list(bey.values())+[posT])
                for v in oth:
                    pairs=[s.lam(v,T,x) for x in (v,)+T]               # lambda_v first
                    vs=[abs(x) for p in pairs for x in p]
                    # lambda signs in terms of d only: o(F_x;x) is fixed by bey[v] true
                    lams=[]
                    for (a,b) in pairs:
                        # b = +-o(T+v); value of b when bey[v] is true
                        val=1 if (b>0)==(bey[v]>0) else -1
                        assert abs(b)==abs(bey[v]); lams.append(-val*a)
                    gate=[[]] if ends else [[-bey[0]],[-bey[1]]]
                    for w in product((1,-1),repeat=5):
                        no=[-x*y for x,y in zip(w,lams)]
                        if w.count(-1)%2==1:
                            for g in gate: C.append(sorted({-e,-bey[v],*g})+no)
                        elif w.count(1)<5 and not (w.count(1)==1 and w[0]==-1) and (ends or v<2):
                            C.append([-e,-bey[v]]+[bey[u] for u in oth if u!=v]+no)
                if s.par:
                    # T with side z: positive iff G has an even number of negative coordinates in T
                    rp=[s.d(*T[:i],s.G,*T[i+1:]) for i in range(4)]
                    gate=[[-bey[v]] for v in oth] if twoends else [[]] if ends else [[-bey[0]],[-bey[1]]]
                    for w in product((1,-1),repeat=5):
                        if w.count(-1)%2==1:
                            for g in gate: C.append([-e]+g+[-x*y for x,y in zip(w,[posT]+rp)])
                    C.append([-e,-z*s.o(*T,s.G)])
                s.rl[T,z]=C; s.A+=C
    def start(s,sym=False):
        s.S1=Solver('glucose4',bootstrap_with=s.A); s.S2=Solver('glucose4',bootstrap_with=s.B)
        s.sym=sym; s.inv={}
        s.o5=[s.lit(('o',t)) for t in comb(s.nm,5)]; s.facts=[]
    def solveraw(s,toks,raw):
        return s.solve(toks,raw=raw) is None
    def solve(s,toks,tmax=600,raw=()):
        """returns None (signs exist) or the list of tokens of a contradiction"""
        t0=time.time(); al=[s.T(k) for k in toks]; back=dict(zip(al,toks)); al0=al; al=al+list(raw); back.update({x:('raw',x) for x in raw})
        while True:
            if time.time()-t0>tmax: raise TimeoutError
            if not s.S1.solve(assumptions=al): return [back[x] for x in s.S1.get_core() or []]
            m=s.S1.get_model(); val=lambda l:(m[abs(l)-1]>0)==(l>0); new=0
            A=al0+[x if val(x) else -x for x in s.o5]
            for (T,z),C in s.rl.items():
                e=s.E(T,z)
                if val(e) or all(any(x!=-e and val(x) for x in c) for c in C): continue
                tg=z*s.o(*T,s.R)
                if s.S2.solve(assumptions=A+[tg]): continue
                core=[x for x in s.S2.get_core() if x!=tg]
                for x in list(core):
                    c=[y for y in core if y!=x]
                    if x in core and not s.S2.solve(assumptions=c+[tg]): core=[y for y in s.S2.get_core() if y!=tg]
                s.facts.append((T,z,core)); new+=1
                for c2 in (s.images(T,z,core) if s.sym else [[-x for x in core]+[e]]): s.S1.add_clause(c2)
                if new>=25: break
            if not new: s.model=m; return None
    def images(s,T,z,core):
        # full ring only: turnings, mirror, exchange of the ends. sg = change of the orientation of space
        for k,v in s.v.items(): s.inv.setdefault(v,k)
        tk={v:k for k,v in s.tok.items()}; n=s.n; out=[]
        for m in (1,-1):
            for r in range(n):
                f=[(m*x+r)%n for x in range(n)]
                for sw in (0,1):
                    F=lambda x:(x^sw) if x<2 else f[x-2]+2
                    sg=m*(-1 if sw else 1); g=lambda t:tuple(sorted(f[a] for a in t)); c=[]
                    for l in core:
                        if l in tk:
                            x=tk[l]
                            y=('W',g(x[1])) if x[0]=='W' else ('H',x[1]^sw,g(x[2])) if x[0]=='H' else ('K',x[1]^sw,g(x[2]),f[x[3]] if isinstance(x[3],int) else x[3])
                            c.append(-s.T(y))
                        else:
                            k=s.inv[abs(l)]; assert k[0]=='o'; c.append(-(1 if l>0 else -1)*sg*s.o(*map(F,k[1])))
                    T2=tuple(map(F,T)); c.append(s.E(tuple(sorted(T2)),z*sg*par(T2))); out.append(c)
        return out
    def shrink(s,toks):
        c=list(toks)
        for x in list(c):
            if x not in c: continue
            r=s.solve([y for y in c if y!=x],20000)
            if r is not None: c=r
        return c
