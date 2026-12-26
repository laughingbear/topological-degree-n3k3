# B221 own geometry: shape from whole-number points, stars, pattern matching. bitmasks for sets of corners.
import numpy as np, itertools as I, re, random
from fractions import Fraction as Fr
from math import lcm
def det_int(M):
    M=[list(map(int,r)) for r in M];n=len(M);s=1;pr=1
    for i in range(n-1):
        if M[i][i]==0:
            j=next((j for j in range(i+1,n) if M[j][i]),None)
            if j is None:return 0
            M[i],M[j]=M[j],M[i];s=-s
        for r in range(i+1,n):
            for c in range(i+1,n):M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//pr
        pr=M[i][i]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def dets(P,r):
    """signs of all r-subsets of the rows of P (r columns); float first, exact where close to zero"""
    V=len(P);S=np.array(list(I.combinations(range(V),r)));X=np.array([[float(x) for x in v] for v in P])
    X/=np.abs(X).max(axis=1,keepdims=True)
    D=np.linalg.det(X[S]);out=np.sign(D).astype(int)
    for i in np.where(np.abs(D)<1e-9)[0]: out[i]=sg(det_int([P[j] for j in S[i]]))
    return {tuple(map(int,s)):int(o) for s,o in zip(S,out)}
class Shape:
    def __init__(s,P):              # P homogeneous rows [1(or m>0),x,y,z,w]
        s.P=P;s.V=V=len(P);s.chi=dets(P,5);s.ok=all(s.chi.values());s.by={}
        if not s.ok:return
        s.B={T:[0,0] for T in I.combinations(range(V),4)}   # [corners on side +, on side -]
        for S,x in s.chi.items():
            for i in range(5):
                T=S[:i]+S[i+1:];o=x*(-1)**(4-i);s.B[T][0 if o>0 else 1]|=1<<S[i]
        s.K={T for T,b in s.B.items() if 0 in b}
        s.E={}
        for T in s.K:
            for e in I.combinations(T,2):s.E[e]=s.E.get(e,0)+1
        s.ok=len(s.E)==V*(V-1)//2 and len(s.K)==V*(V-3)//2
    def deg(s,a,b):return s.E[(a,b) if a<b else (b,a)]
    def side(s,T,x):return 1 if s.B[T][0]>>x&1 else -1
    def star(s,p,q):
        nb={}
        for T in s.K:
            if p in T and q in T:
                a,b=[x for x in T if x!=p and x!=q];nb.setdefault(a,[]).append(b);nb.setdefault(b,[]).append(a)
        R=[min(nb)];R.append(nb[R[0]][0])
        while len(R)<len(nb):R.append([x for x in nb[R[-1]] if x!=R[-2]][0])
        k=len(R);st=type('Star',(),{})();st.p,st.q,st.R,st.k=p,q,R,k
        st.F={};st.surf={}
        for f,(v,u) in (('p',(p,q)),('q',(q,p))):
            st.F[f]={t for t in I.combinations(range(k),3) if 1<<v in s.B[tuple(sorted([u]+[R[i] for i in t]))]}
            st.surf[f]={t for t in st.F[f] if tuple(sorted([v]+[R[i] for i in t])) in s.K}
        st.W=[t for t in I.combinations(range(k),4) if (1<<p|1<<q) in s.B[tuple(sorted(R[i] for i in t))]]
        return st
def read(fn):
    P=[]
    for l in open(fn):
        a=l.split()
        if not a:continue
        if a[0]=='pattern':c=dict(id=int(a[1]),obj=[]);P.append(c)
        elif a[0]=='nodes':c['n']=int(a[1]);c['T']=[tuple(map(int,x.split(','))) for x in a[2:]]
        elif a[0]=='mode':c['mode']=a[1]
        elif a[0]=='told':pass
        elif a[0]=='S':c['obj'].append(('S',None,(int(a[1]),int(a[2])),None))
        else:c['obj'].append((a[0],a[1],tuple(map(int,a[2:5])),a[5] if a[0]=='T' else None))
    return P
def match(p,st):
    """all placements corner->ring index (order kept or mirrored), both names of the ends; geometry only (kinds not looked at)"""
    if p['n']>st.k:return
    W=[frozenset(t) for t in st.W];k=st.k
    nbr={}
    for t in W:
        for x in t:nbr.setdefault(t-{x},[]).append(t)
    T=p['T'];order=[T[0]];left=list(T[1:])
    while left:
        t=next(t for t in left if any(len(set(t)&set(o))==3 for o in order));order.append(t);left.remove(t)
    seen=set()
    for w in W:
        for perm in I.permutations(w):
            m=dict(zip(order[0],perm));used={w};ok=True
            for t in order[1:]:
                kn=[c for c in t if c in m]
                if len(kn)==4:
                    U=frozenset(m[c] for c in t)
                    if U not in W or U in used:ok=False;break
                    used.add(U);continue
                f=frozenset(m[c] for c in kn);c2=[U for U in nbr.get(f,[]) if U not in used]
                if len(c2)!=1:ok=False;break
                U=c2[0];used.add(U);m[[c for c in t if c not in m][0]]=next(iter(U-f))
            if not ok or len(set(m.values()))<len(m):continue
            s=[m[c] for c in sorted(m)];d=sum(s[(i+1)%len(s)]<s[i] for i in range(len(s)))
            if d not in(1,len(s)-1):continue
            for sw in (0,1):
                key=(tuple(s),sw)
                if key in seen:continue
                good=True
                for ty,f,c,kd in p['obj']:
                    if ty=='S':
                        if (m[c[0]]-m[c[1]])%k not in(1,k-1):good=False;break
                        continue
                    g=f if not sw else ('q' if f=='p' else 'p');t=tuple(sorted(m[x] for x in c))
                    if t not in st.F[g] or (ty in 'MH' and t not in st.surf[g]):good=False;break
                    if ty=='M' and any((m[c[0]]-m[x])%k not in(1,k-1) for x in c[1:]):good=False;break
                if good:seen.add(key);yield m,sw
def load(fn,idx=None):
    for i,l in enumerate(open(fn)):
        if idx is not None and i not in idx:continue
        P=[]
        for x in re.findall(r'\(([^()]*)\)',l):
            v=[Fr(y) for y in x.split(',')];m=lcm(*[a.denominator for a in v]);P.append([m]+[int(a*m) for a in v])
        yield P
