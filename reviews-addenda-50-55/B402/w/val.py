# validate pp.py on real shapes: real signs satisfy the base relations; every forced fact is really exact; occurrences of listed patterns pay rho
import sys,random,itertools as I,numpy as np
sys.path.insert(0,'w'); from pp import *
W5={}
class Sh:
    def __init__(s,l):
        a=l.split();s.V=int(a[1]);z=np.array(list(map(float,a[2:]))).reshape(s.V,8);X=np.c_[np.ones(s.V),z[:,:4]];w=z[:,4:]
        s.g={S:int(np.sign(np.linalg.det(X[list(S)]))) for S in I.combinations(range(s.V),5)}
        s.c={S:int(np.sign(np.linalg.det(w[list(S)]))) for S in I.combinations(range(s.V),4)}
        s.gl=1
    def G(s,t): return s.g[tuple(sorted(t))]*perm_sign(t)
    def C(s,t): return s.c[tuple(sorted(t))]*perm_sign(t)
    def lam(s,S): 
        g=s.G(S)*s.gl; return [(-1)**i*g*s.C(S[:i]+S[i+1:]) for i in range(5)]
    def bey(s,T):
        T=tuple(sorted(T))
        if T not in s.B:
            p=frozenset(x for x in range(s.V) if x not in T and s.G(T+(x,))>0);r=frozenset(x for x in range(s.V) if x not in T)-p;s.B[T]=(p,r)
        return s.B[T]
    def ex(s,T,B): return frozenset(B) in s.bey(T)
def degree_sign(s):
    # choose the sign with d>0 through any direction: use exact count at random y - here via Lemma-free vote of positive surface
    pass
random.seed(int(sys.argv[2])); lines=[l for l in open(sys.argv[1])]; random.shuffle(lines)
import time;t0=time.time();tl=float(sys.argv[3])
nO=0;nf=0;bad=0;und=0
for l in lines:
    if time.time()-t0>tl: break
    s=Sh(l);s.B={}
    s.gl=random.choice((1,-1)) # global sign is irrelevant for forcedness
    V=s.V;surf=[T for T in I.combinations(range(V),4) if s.ex(T,())]
    e=[(p,q) for p in range(V) for q in range(V) if p!=q]; random.shuffle(e)
    for p,q in e[:6]:
        adj={}
        for T in surf:
            if p in T and q in T:
                a,b=[x for x in T if x not in(p,q)];adj.setdefault(a,[]).append(b);adj.setdefault(b,[]).append(a)
        k=len(adj)
        if k<5: continue
        o=[min(adj)];o.append(adj[o[0]][0])
        while len(o)<k: o.append([x for x in adj[o[-1]] if x!=o[-2]][0])
        # orientation g(p q c c' c'')=+
        if s.G((p,q,o[0],o[1],o[2]))<0: o=o[::-1]
        assert all(s.G((p,q)+t)>0 for t in I.combinations(o,3))
        W=[]
        for T in I.combinations(range(k),4):
            t=tuple(o[i] for i in T)
            if s.ex(t,(p,q)):
                pos=s.G((p,)+t)>0; assert pos==(s.G((q,)+t)>0)
                W.append(T if pos else T[1:]+T[:1])   # ac at q iff g(p abcd)>0
        assert len(W)==k-3
        # random connected subtree
        m=random.randint(1,min(len(W),6)); O=[random.choice(W)]
        while len(O)<m: O.append(random.choice([x for x in W if x not in O and any(len(set(x)&set(y))==3 for y in O)]))
        cs=sorted({x for T in O for x in T}); idx={c:i for i,c in enumerate(cs)}; n=len(cs); 
        obj=[]
        for t in I.combinations(cs,3):
            r=tuple(o[i] for i in t); j=tuple(idx[i] for i in t)
            if not any(set(t)<=set(T) for T in O): continue
            for sv,ot,nm in((p,q,'p'),(q,p,'q')):
                if s.ex(r+(ot,),(sv,)):
                    # check the kind: fan at sv contains ac for q-kind
                    if random.random()<.7: obj.append(['H' if s.ex(r+(sv,),()) else 'T',nm]+list(map(str,j))+['*'])
        for a,b in I.combinations(cs,2):
            if s.ex((o[a],o[b],p,q),()) and random.random()<.7: obj.append(['S',str(idx[a]),str(idx[b])])
        pat=dict(id=0,n=n,nodes=[tuple(idx[i] for i in T) for T in O],obj=obj,rho=1)
        # avoid sign assumptions: build model with hard/pos dropped (they are about clean kinds), keep geometry
        mm=M(pat); real=[o[c] for c in cs]+[p,q]
        nam=range(n+2)
        gass=[(mm.V(('g',S)) if s.G(tuple(real[i] for i in S))>0 else -mm.V(('g',S))) for S in I.combinations(nam,5)]
        cv={S:s.C(tuple(real[i] for i in S)) for S in I.combinations(nam,4)}
        # base geometry satisfiable with real g ; V with real c
        mm2=M(dict(pat,obj=[x for x in obj if x[0]=='S']))
        cass=[(mm2.V(('c',S)) if cv[S]>0 else -mm2.V(('c',S))) for S in cv]
        gass2=[(mm2.V(('g',S)) if s.G(tuple(real[i] for i in S))>0 else -mm2.V(('g',S))) for S in I.combinations(nam,5)]
        if not mm2.A.solve(assumptions=gass2+cass): bad+=1;print('BASE BAD',pat)
        nO+=1
        st=set(gass)
        for T,B,kk in mm.facts:
            t=tuple(real[i] for i in T);b=frozenset(real[i] for i in B)
            pb,pr=s.bey(t); inn=set(real)
            if (pb&inn)==b: side=1;full=pb
            elif (pr&inn)==b: side=-1;full=pr
            else: continue
            truth=full==b
            eL=mm.L('g',T+(mm.e,))*side*perm_sign(t)
            forced=not mm.X.solve(assumptions=[eL]+gass)
            if forced:
                nf+=1
                if not truth: bad+=1;print('FORCED BUT FALSE',T,B,kk,pat)
            elif truth: und+=1
print('subtrees',nO,'forced facts',nf,'bad',bad,'true but not forced',und)
