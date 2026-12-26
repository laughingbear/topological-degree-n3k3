# own sign program for (P-price): lazy learning of "nobody else beyond"
import sys,itertools as I,time
from pysat.solvers import Solver
from pysat.card import CardEnc
def parse(fn):
    out=[];cur=None
    for l in open(fn):
        w=l.split()
        if not w: continue
        if w[0]=='pattern': cur=dict(id=int(w[1]),obj=[]);out.append(cur)
        elif w[0]=='nodes': cur['n']=int(w[1]);cur['nodes']=[tuple(map(int,x.split(','))) for x in w[2:]]
        elif w[0]=='rho': cur['rho']=int(w[1])
        elif w[0]=='mode': pass
        else: cur['obj'].append(w)
    return out
def perm_sign(t):
    s=1;t=list(t)
    for i in range(len(t)):
        for j in range(i+1,len(t)):
            if t[i]>t[j]: s=-s
    return s
class M:
    # corners: ring 0..n-1, p=n, q=n+1, outsider e=n+2
    def __init__(s,pat,useV=True,rho=None):
        s.pat=pat;n=s.n=pat['n'];s.p=n;s.q=n+1;s.e=n+2;N=n+2
        s.rho=pat['rho'] if rho is None else rho
        s.vid={};s.cnt=0
        s.A=Solver('cadical153');s.X=Solver('cadical153')
        ring=range(n);nam=range(N)
        # stated tetrahedra: list of (T, exact beyond set)  beyond=side; for empty set nothing beyond
        s.st=[]
        s.pos=[]   # positive surface tetrahedra (sign known) 
        s.hard=[]  # clean fan triangles (sv, other, xyz, kind)
        for nd in pat['nodes']: s.st.append((tuple(sorted(nd)),frozenset((s.p,s.q))))
        sides=set();sidefan={s.p:set(),s.q:set()}
        for o in pat['obj']:
            if o[0]=='S': sides.add(frozenset(map(int,o[1:3])));continue
            sv=s.p if o[1]=='p' else s.q; ot=s.q if sv==s.p else s.p
            t=tuple(map(int,o[2:5]))
            kind='*' if o[0]!='T' else o[5]
            s.hard.append((sv,ot,t,kind)); s.st.append((tuple(sorted(t+(ot,))),frozenset((sv,))))
            for a,b in I.combinations(t,2): sidefan[sv].add(frozenset((a,b)))
            if o[0] in 'HM':
                s.st.append((tuple(sorted(t+(sv,))),frozenset())); s.pos.append(tuple(sorted(t+(sv,))))
            if o[0]=='M':
                c,l,r=t; sides.add(frozenset((c,l)));sides.add(frozenset((c,r)))
        sides|=sidefan[s.p]&sidefan[s.q]
        for x in sides:
            T=tuple(sorted(x))+(s.p,s.q); s.st.append((T,frozenset()))
            if x in sidefan[s.p]|sidefan[s.q]: s.pos.append(T)
        # node chirality: ac in fan at q  <=> g(p,a,b,c,d)=+ for circular order (derived)
        # ---- relations
        for S in I.combinations(nam,6):
            for ab in I.combinations(S,2):
                pass
            if useV:
                for ab in I.combinations(S,2):
                    r=[x for x in S if x not in ab]; s.gp(s.A,'c',ab,r)
            s.g2(s.A,S)
        for S in I.combinations(nam,7):
            for k in I.combinations(S,3): s.gp(s.A,'g',k,[x for x in S if x not in k])
        for t in I.combinations(ring,3): s.A.add_clause([s.L('g',(s.p,s.q)+t)])
        e=s.e
        for S in I.combinations(nam,5): s.g2(s.X,S+(e,))
        for S in I.combinations(nam,6):
            S=S+(e,)
            for k in I.combinations(S,3): s.gp(s.X,'g',k,[x for x in S if x not in k])
        # stated beyond sets, named and outsider
        for T,B in s.st:
            o=[x for x in nam if x not in T]
            ref=o[0]; 
            for x in o[1:]: s.eq(s.A,s.L('g',T+(ref,)),s.L('g',T+(x,)),(ref in B)==(x in B))
            s.eq(s.X,s.L('g',T+(ref,)),s.L('g',T+(e,)),not(ref in B))
        # a tetra with everybody on one side: fine
        for T in s.pos:
            v=[x for x in nam if x not in T][0]
            s.lamclause([],T+(v,),4,True)
        s.br={}
        for sv,ot,t,kind in s.hard: s.pat51([],sv,(ot,)+t,kind)
        s.brl=[]
        s.learned=set();s.nl=0
        # fact list
        s.facts=[]
        for t in I.combinations(ring,3):
            for a,b in ((s.p,s.q),(s.q,s.p)):
                T=t+(a,)
                s.facts.append((T,frozenset((b,)),'fan'))
                s.facts.append((T,frozenset(),'F0'))
                for c in ring:
                    if c not in t: s.facts.append((T,frozenset((c,)),'F1'))
        for T in I.combinations(ring,4):
            s.facts.append((T,frozenset((s.p,s.q)),'F2'))
            for c in ring:
                if c not in T: s.facts.append((T,frozenset((s.p,s.q,c)),'F3'))
    def V(s,k):
        if k not in s.vid: s.cnt+=1;s.vid[k]=s.cnt
        return s.vid[k]
    def L(s,ty,t): # literal: orientation sign of the tuple is +
        return s.V((ty,tuple(sorted(t))))*perm_sign(t)
    def gp(s,slv,ty,k,r):
        k=tuple(k);a,b,c,d=r
        def pr(x,y,z,w,sg): return s.L(ty,k+(x,y)),s.L(ty,k+(z,w)),sg
        P=[pr(a,b,c,d,1),pr(a,c,b,d,-1),pr(a,d,b,c,1)]
        # products not all equal : forbid all + and all -
        for tgt in (1,-1):
            # each term: L1*L2*sg==tgt ; enumerate L1
            for m in I.product((1,-1),repeat=3):
                cl=[]
                for (x,y,sg),z in zip(P,m): cl+= [-z*x, -(z*sg*tgt)*y]
                slv.add_clause(cl)
    def g2(s,slv,S):
        ls=[s.L('g',S[:i]+S[i+1:])*(-1)**i for i in range(6)]
        for q in I.combinations(ls,4): slv.add_clause(list(q)); slv.add_clause([-x for x in q])
    def eq(s,slv,a,b,same):
        if not same: b=-b
        slv.add_clause([a,-b]);slv.add_clause([-a,b])
    def lam(s,S,i): return s.L('g',S),s.L('c',S[:i]+S[i+1:]),(-1)**i
    # lambda_i = (-1)^i g chi. clauses under both signs of g
    def lamclause(s,pre,S,i,pos,extra=[]):
        g,c,sg=s.lam(S,i); w=sg if pos else -sg
        for z in (1,-1): s.A.add_clause(list(pre)+list(extra)+[-z*g, z*w*c])
    def allowed(s,pre,S,ok,extra=[]):
        # ok(vec) on 5 lambda
        g=s.L('g',S);cs=[s.L('c',S[:i]+S[i+1:])*(-1)**i for i in range(5)]
        for z in (1,-1):
            for v in I.product((1,-1),repeat=5):
                if not ok(v): s.A.add_clause(list(pre)+list(extra)+[-z*g]+[-(z*v[i])*cs[i] for i in range(5)])
    def pat51(s,pre,v,T,kind='*',extra=[]):
        S=(v,)+tuple(T)
        def ok(l):
            if sum(x>0 for x in l)==5: return kind in('*','5')
            if sum(x>0 for x in l)==1 and l[0]<0:
                i=[j for j in range(5) if l[j]>0][0]
                if kind=='*': return True
                if kind=='X': return i==1      # T[0]=other end
                if kind[:2]=='1:': return S[i]==int(kind[2:]) and i>1
            return False
        s.allowed(pre,S,ok,extra)
    def solve(s,maxit=20000,tl=1e9):
        t0=time.time();it=0
        if s.rho>1: # at most rho-1 cheap facts broken
            for T,B,k in s.facts:
                if k in('F1','F3'): s.br[(T,B)]=s.V(('b',T,B))
            
            ce=CardEnc.atmost(list(s.br.values()),s.rho-1,top_id=s.cnt); s.cnt=max(s.cnt,ce.nv)
            for c in ce.clauses: s.A.add_clause(c)
        nam=range(s.n+2)
        while True:
            it+=1
            if time.time()-t0>tl: return 'TIME',it,s.nl
            if not s.A.solve(): return 'UNSAT',it,s.nl
            mod=s.A.get_model();val=lambda l:(abs(l)<=len(mod) and mod[abs(l)-1]>0)==(l>0)
            new=0
            for T,B,k in s.facts:
                o=[x for x in nam if x not in T]
                gs={x:val(s.L('g',T+(x,))) for x in o}
                if k=='F0':
                    if len(set(gs.values()))!=1: continue
                else:
                    if len({gs[x] for x in B})!=1 or any(gs[x]==gs[min(B)] for x in o if x not in B): continue
                # violated by model?
                if (T,B) in s.br and val(s.br[(T,B)]): continue
                if not s.viol(T,B,k,val): continue
                bl=(s.L('g',T+(min(B),)) if B else -s.L('g',T+(o[0],)))
                side=gs[min(B)] if B else not gs[o[0]]
                eL=s.L('g',T+(s.e,)); eL=eL if side else -eL
                ass=[eL]+[ (lambda l: l if val(l) else -l)(s.V(('g',S))) for S in I.combinations(nam,5)]
                if s.X.solve(assumptions=ass): continue
                core=set(s.X.get_core() or [])
                # minimise a little
                core.discard(eL)
                cl=list(core)
                if len(cl)<60:
                    i=0
                    while i<len(cl):
                        t=cl[:i]+cl[i+1:]
                        if not s.X.solve(assumptions=[eL]+t):
                            cc=set(s.X.get_core() or []);cl=[x for x in t if x in cc] if True else t
                            i=0 if False else min(i,len(cl))
                        else: i+=1
                sidel=[(lambda l: l if val(l) else -l)(s.L('g',T+(x,))) for x in o]
                pre=[-x for x in set(cl)|set(sidel)]
                s.learn(pre,T,B,k); new+=1;s.nl+=1
            if new==0:
                s.model={k:mod[i-1]>0 for k,i in s.vid.items() if i<=len(mod)}
                return 'SAT',it,s.nl
    def lamv(s,S,val):
        g=val(s.L('g',S)); return [ (val(s.L('c',S[:i]+S[i+1:]))==g)==(i%2==0) for i in range(5)]
    def viol(s,T,B,k,val):
        nam=range(s.n+2)
        if k=='F0':
            v=[x for x in nam if x not in T][0]; return not s.lamv(T+(v,),val)[4]
        if k in('fan','F1'):
            l=s.lamv((min(B),)+T,val); return not(all(l) or(sum(l)==1 and not l[0]))
        if k=='F2': return any(sum(s.lamv((v,)+T,val))%2==0 for v in B)
        c=[x for x in B if x<s.n][0]; return sum(s.lamv((c,)+T,val))%2==0
    def learn(s,pre,T,B,k):
        nam=range(s.n+2); ex=[s.br[(T,B)]] if (T,B) in s.br else []
        if k=='F0':
            v=[x for x in nam if x not in T][0]; s.lamclause(pre,T+(v,),4,True)
        elif k in('fan','F1'): s.pat51(pre,min(B),T,'*',ex)
        elif k=='F2':
            for v in B: s.allowed(pre,(v,)+T,lambda l:sum(x>0 for x in l)%2==1)
        else:
            c=[x for x in B if x<s.n][0]; s.allowed(pre,(c,)+T,lambda l:sum(x>0 for x in l)%2==1,ex)
if __name__=='__main__':
    ps=parse(sys.argv[1]); a=int(sys.argv[2]);b=int(sys.argv[3])
    for pt in ps[a:b]:
        t=time.time();m=M(pt); r=m.solve(tl=1500)
        print(pt['id'],'n',pt['n'],'rho',m.rho,*r,round(time.time()-t,1),flush=True)
