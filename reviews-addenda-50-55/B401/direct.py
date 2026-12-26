"""direct evaluation of a real star from coordinates X and vectors W, no solver. Everything from determinants."""
from shapes import *
from collections import Counter
class Star:
    def __init__(s,X,W,F,p,q):
        s.X,s.W,s.F,s.p,s.q=X,W,F,p,q;s.g=G_or(X);V=s.V=len(X);s.FS=set(map(frozenset,F))
        s.R,s.N=star(X,F,p,q);s.k=len(s.R);s.pos={c:i for i,c in enumerate(s.R)};s.cc={};s.bb={}
    def chi(s,*t):
        t=tuple(t)
        if t not in s.cc: s.cc[t]=1 if np.linalg.det(s.W[list(t)])>0 else -1
        return s.cc[t]
    def lam(s,S):  # signs of the simplex S (tuple): i -> sign of face opposite S[i]
        gs=s.g(*S);return [(-1)**i*gs*s.chi(*[S[j] for j in range(5) if j!=i]) for i in range(5)]
    def beyond(s,T):
        T=tuple(sorted(T))
        if T not in s.bb:
            d={1:[],-1:[]}
            for x in range(s.V):
                if x not in T: d[s.g(*T,x)].append(x)
            s.bb[T]=(set(d[1]),set(d[-1]))
        return s.bb[T]
    def isB(s,T,B): return set(B) in s.beyond(T)
    def clean(s,en,t):
        """fan triangle t of the fan at (en, other): kind if clean else None; also (inner sides, hidden surface)"""
        o=s.p+s.q-en;t=list(t);assert s.isB(t+[o],{en})
        S=tuple([en,o]+t);L=s.lam(S);neg=[S[i] for i in range(5) if L[i]<0]
        inner=sum(frozenset([en,o]+[x for x in t if x!=y]) not in s.FS for y in t);hid=frozenset(t+[en]) in s.FS
        pos=[S[i] for i in range(5) if L[i]>0]
        if len(pos)==5: return ('5',inner,hid)
        if len(pos)==1 and pos[0]!=en:
            for y in S:  # negative faces containing en must be inner
                if y!=en and y!=pos[0] and frozenset(set(S)-{y}) in s.FS: return None
            return ('X' if pos[0]==o else '1:%d'%pos[0],inner,hid)
        return None
    def charges(s):
        """list (fact, units, ring corners)"""
        R=s.R;p,q=s.p,s.q;out=[]
        for f in s.FS:                                            # F0
            if len(f&{p,q})==1 and len(f&set(R))==3:
                T=sorted(f);x=[y for y in range(s.V) if y not in f][0]
                if s.g(*T,x)*s.chi(*T)<0: out.append((('F0',tuple(T)),6,sorted(f&set(R))))
        for C in I.combinations(sorted(R),4):
            for o in (p,q):                                       # F1
                S=C+(o,);L=s.lam(S);np_=sum(x>0 for x in L)
                for c in C:
                    if not (np_==5 or (np_==1 and L[S.index(c)]<0)):
                        if s.isB([y for y in S if y!=c],{c}): out.append((('F1',S,c),1,C))
            b=s.beyond(C)
            for v in (p,q):
                if {p,q} in b and sum(x>0 for x in s.lam(C+(v,)))%2==0: out.append((('F2',C,v),3,C))
            for c in R:
                if c not in C and {p,q,c} in b and sum(x>0 for x in s.lam(C+(c,)))%2==0: out.append((('F3',C,c),1,sorted(C+(c,))))
        return out
    def place(s,C):
        """tetrahedra (index in N) that carry the charge of a fact with ring corners C (Lemma 4)"""
        P=[frozenset(s.pos[c] for c in C)][0];N=[set(x) for x in s.N]
        nb={i:[j for j in range(len(N)) if len(N[i]&N[j])==3] for i in range(len(N))}
        Sc=[set(i for i in range(len(N)) if c in N[i]) for c in P]
        co=set.intersection(*Sc)
        if co: return sorted(co)[:2] if len(P)==3 else [min(co)]
        for A,B in I.combinations(Sc,2):
            if not A&B: # path from A to B: take the last tetrahedron of A on it
                par_={a:None for a in A};L=list(A)
                for x in L:
                    if x in B:
                        while par_[x] is not None: x=par_[x]
                        return [x]
                    for y in nb[x]:
                        if y not in par_: par_[y]=x;L.append(y)
        raise Exception
    def damage(s):
        D=[0]*len(s.N)
        for f,u,C in s.charges():
            pl=s.place(C)
            for i in pl: D[i]+= (3 if f[0]=='F0' else u)
        return D
    def border(s):
        """fan triangles as (end, (positions)) with node index"""
        cnt=Counter(frozenset(t) for x in s.N for t in I.combinations(x,3));out=[]
        for i,(a,b,c,d) in enumerate(s.N):
            for t,e in (((a,b,c),s.q),((a,c,d),s.q),((a,b,d),s.p),((b,c,d),s.p)):
                if cnt[frozenset(t)]==1: out.append((e,tuple(s.R[x] for x in t),i))
        return out
