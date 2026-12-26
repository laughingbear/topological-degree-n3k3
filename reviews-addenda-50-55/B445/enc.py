# B445's own encoding, written from the text only
import itertools as I, sys, random, pickle
from collections import defaultdict
B=[0,1]
names=[('a',e1,e2) for e1 in(-1,0,1) for e2 in(-1,0,1)]+[('b',x,y) for x in B for y in B]+[('c',x,y) for x in B for y in B]
ID={n:i for i,n in enumerate(names)}; n=17
members=[(ID['a',u[0]-v[0],u[1]-v[1]],ID[('b',)+u],ID[('c',)+v]) for u in I.product(B,B) for v in I.product(B,B)]
def psign(t):
    s=1
    for i in range(len(t)):
        for j in range(i):
            if t[j]>t[i]: s=-s
    return s
quads=list(I.combinations(range(n),4)); Q={q:i+1 for i,q in enumerate(quads)}
# ---- windows from real words with real integers
S=list(I.product(B,B))
def value(word,dic):  # word: list of letters or 'L1'/'L2'; dic: symbol->letter ; returns (j,k)
    j=k=1
    for p,s in enumerate(word):
        x,y=dic.get(s,s) if isinstance(s,str) else s
        j+=x*3**p;k+=y*3**p
    return j,k
def window(word1,sym='L'):
    # 1-parameter word -> 7 points as ('a',i),('b',j),('c',k), in the order of section 3
    j0,k0=value(word1,{sym:(0,0)}); j1,k1=value(word1,{sym:(1,1)}); d=j1-j0
    assert d==k1-k0>0
    return [('a',j0-k0-d),('a',j0-k0),('a',j0-k0+d),('b',j0),('b',j0+d),('c',k0),('c',k0+d)]
def windows_of(W):
    # W a 2-parameter word; returns list of nine windows as 17-point ids, checks distinctness
    N=len(W); m=(3**N+1)//2
    real={}
    f=lambda s1,s2:value(W,{'L1':s1,'L2':s2})
    for u in S:
        for v in S:
            j,k=f((u[0],v[0]),(u[1],v[1]))
            assert 1<=j<=m and 1<=k<=m
            for key,val in ((('b',)+u,('b',j)),(('c',)+v,('c',k)),(('a',u[0]-v[0],u[1]-v[1]),('a',j-k))):
                assert real.setdefault(key,val)==val
    assert len(real)==17 and len(set(real.values()))==17
    inv={v:ID[k] for k,v in real.items()}
    out={}
    for V in [('L','L')]+[('L',s) for s in S]+[(s,'L') for s in S]:
        w=[V[0] if s=='L1' else V[1] if s=='L2' else s for s in W]
        out[V]=[inv[p] for p in window(w)]
    return out
WIN=windows_of(['L1','L2'])
def glue(wins):
    par=list(range(len(quads)+1)); sg=[1]*(len(quads)+1)
    def find(x):
        s=1
        while par[x]!=x: s*=sg[x]; x=par[x]
        return x,s
    w0=wins[0]
    for w in wins[1:]:
        for pos in I.combinations(range(7),4):
            A=[w0[i] for i in pos];C=[w[i] for i in pos]
            a,sa=find(Q[tuple(sorted(A))]);c,sc=find(Q[tuple(sorted(C))])
            sa*=psign(A);sc*=psign(C)
            if a==c: assert sa==sc,'glued to own negative'
            else: par[a]=c; sg[a]=sa*sc
    return {q:find(Q[q])[0]*find(Q[q])[1] for q in quads}
class Enc:
    def __init__(s,wins): 
        s.lit=glue(wins) if wins else {q:Q[q] for q in quads}
        s.classes=len({abs(v) for v in s.lit.values()})
    def L(s,*t): return psign(t)*s.lit[tuple(sorted(t))]
    def add(s,cl,out):
        c=set(cl)
        if any(-x in c for x in c): return
        out.add(tuple(sorted(c)))
    def G(s):
        out=set()
        for e in I.combinations(range(n),2):
            rest=[x for x in range(n) if x not in e]
            for r,t,u,v in I.combinations(rest,4):
                A=(s.L(*e,r,t),s.L(*e,u,v));Bb=(s.L(*e,r,u),s.L(*e,t,v));C=(s.L(*e,r,v),s.L(*e,t,u))
                # A - B + C = 0 : products A, -B, C not all of one sign
                for x in I.product((1,-1),repeat=3):
                    pass
                for sgn in (1,-1):
                    for x,y,z in I.product((1,-1),repeat=3):
                        # forbid A0=x,A1=x*sgn ; B0=y,B1=-y*sgn ; C0=z,C1=z*sgn
                        s.add([-x*A[0],-x*sgn*A[1],-y*Bb[0],y*sgn*Bb[1],-z*C[0],-z*sgn*C[1]],out)
        return out
    def F(s):
        out=set()
        for t,u in I.combinations(members,2):
            com=[p for p in t if p in u]; assert len(com)<=1
            T=[p for p in t if p not in com];U=[p for p in u if p not in com]
            cols=[T+U] if com else [[x for x in T+U if x!=d] for d in T+U]
            for v in cols:
                co=[(-1)**i*s.L(*com,*[y for y in v if y!=x]) for i,x in enumerate(v)]
                w=[c if x in T else -c for c,x in zip(co,v)]
                s.add(w,out); s.add([-c for c in w],out)
        return out
# ---- shapes of three members and rank-5 rules
def shape(tr):
    """roles: list of points ordered so that equal shapes get equal abstract triples"""
    best=None
    for o in I.permutations(tr):
        for ps in I.product(*[list(I.permutations(t)) for t in o]):
            m={};ab=[]
            for t in ps: ab.append(tuple(m.setdefault(p,len(m)) for p in t))
            key=tuple(ab)
            if best is None or key<best[0]: best=(key,[list(m)])
            elif key==best[0]: best[1].append(list(m))
    k,l=best
    return k,[list(x) for x in {tuple(x) for x in l}]
from pysat.solvers import Solver
class Rank5:
    def __init__(s,key):
        s.key=key;s.k=max(max(t) for t in key)+1;s.e=s.k;v=list(range(s.k+1))
        s.V={q:i+1 for i,q in enumerate(I.combinations(v,5))}
        s.S=Solver('cadical153') if False else Solver('m22')
        L=s.L
        for e in I.combinations(v,3):
            rest=[x for x in v if x not in e]
            for r,t,u,w in I.combinations(rest,4):
                A=(L(*e,r,t),L(*e,u,w));Bb=(L(*e,r,u),L(*e,t,w));C=(L(*e,r,w),L(*e,t,u))
                for vals in I.product((1,-1),repeat=6):
                    p=(vals[0]*vals[1],-vals[2]*vals[3],vals[4]*vals[5])
                    if p[0]==p[1]==p[2]:
                        s.S.add_clause([-x*y for x,y in zip(vals,A+Bb+C)])
        for t in key:
            rest=[x for x in v if x not in t]
            for p,q,r in I.combinations(rest,3):
                c=[L(*t,p,q),L(*t,q,r),L(*t,r,p)]
                s.S.add_clause(c);s.S.add_clause([-x for x in c])
        s.quads=list(I.combinations(range(s.k),4))
    def L(s,*t): return psign(t)*s.V[tuple(sorted(t))]
    def core(s,signs):  # signs: dict quad->+-1; returns None if consistent, else minimal violated pattern
        asm=[signs[q]*s.V[q+(s.e,)] for q in s.quads]
        if s.S.solve(assumptions=asm): return None
        c=list(s.S.get_core())
        i=0
        while i<len(c):
            d=c[:i]+c[i+1:]
            if s.S.solve(assumptions=d): i+=1
            else:
                k=set(s.S.get_core() or []); c=[x for x in d if x in k] if i==0 else d
                
        inv={s.V[q+(s.e,)]:q for q in s.quads}
        return tuple(sorted((inv[abs(x)],1 if x>0 else -1) for x in c))
R5={}
def r5(key):
    if key not in R5: R5[key]=Rank5(key)
    return R5[key]
TR=[shape(t) for t in I.combinations(members,3)]
BY=defaultdict(list)
for k,l in TR: BY[k].extend(l)
if __name__=='__main__':
    print(len(members),len(quads)); 
    for k in WIN: print(k,[names[p] for p in WIN[k]])
    random.seed(1)
    for _ in range(300):
        N=random.randint(2,7)
        while 1:
            W=[random.choice(S+['L1','L2']) for _ in range(N)]
            if 'L1' in W and 'L2' in W and W.index('L1')<W.index('L2'): break
        assert windows_of(W)==WIN
    print('300 random 2-parameter words give the same nine windows')
    print('classes 9:',Enc(list(WIN.values())).classes,' 8:',Enc(list(WIN.values())[1:]).classes,' none:',Enc(None).classes)
    for k,l in BY.items(): print(k,'points',max(map(max,k))+1,'triples',sum(1 for x in TR if x[0]==k),'embeddings',len(l), 'satisfiable alone',r5(k).S.solve())
