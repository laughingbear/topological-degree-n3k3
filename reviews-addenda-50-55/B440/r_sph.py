# sphere of P822 rule 2, built from the text; folds read off the sphere; exact integers
import sys,itertools
from collections import defaultdict
from fractions import Fraction
def det(M):
    M=[list(r) for r in M];n=len(M);s=1;prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for r in range(k+1,n):
                if M[r][k]!=0: M[k],M[r]=M[r],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
def sphere(m,M):
    q=4*(M+m);X={}
    for j in range(1,m+1):
        X['B',j]=(1,-(M+j),0,q**(2*j-1)); X['C',j]=(1,M+j,q**(2*j),0)
    X['o',0]=(-1,0,-q*q,-q)
    def A(i):
        X['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)
        return ('A',i)
    st=defaultdict(list)
    for j in range(1,m):
        for k in range(1,m): st[2*((j-k)//2)].append((('B',j),('B',j+1),('C',k),('C',k+1)))
    T=[];G=defaultdict(int)
    def bd(t): return [((-1)**i,t[:i]+t[i+1:]) for i in range(len(t))]
    def add(ch,c,t):
        srt=sorted(t);p=1
        for a in range(len(t)):
            for b in range(a): p*= -1 if t[b]>t[a] else 1
        ch[tuple(srt)]+=c*p
    for i,cells in st.items():
        a=A(i);D=defaultdict(int);own={}
        for c in cells:
            assert det([X[v] for v in c])>0
            for s,t in bd(c):
                add(D,s,t);own.setdefault(tuple(sorted(t)),[]).append([v for v in c if v not in t][0])
        near=defaultdict(int)
        for t,c in D.items():
            if c==0: continue
            assert abs(c)==1 and len(own[t])==1
            far=(det([X[a]]+[X[v] for v in t])>0)==(det([X[own[t][0]]]+[X[v] for v in t])>0)
            if far:
                T.append((a,)+t if c>0 else (a,t[1],t[0],t[2])); add(G,c,t)
                for s,e in bd(t): add(G,-c*s,(a,)+e)
    K=list(T)
    # T=sum a*D ; dT=G ; K=T-o*G
    for t,c in G.items():
        if c: assert abs(c)==1; K.append((('o',0),)+(t if c<0 else (t[1],t[0],t[2])))
    for t in K: assert det([X[v] for v in t])>0,t
    return q,X,K
def folds(X,K):
    adj=defaultdict(list)
    for t in K:
        for v in t: adj[frozenset(t)-{v}].append(v)
    assert all(len(x)==2 for x in adj.values())
    return adj
def relation(X,s,x,y):
    five=[x,y]+list(s)
    co=[(-1)**i*det([X[v] for j,v in enumerate(five) if j!=i]) for i in range(5)]
    if co[0]<0: co=[-c for c in co]
    assert co[0]>0 and co[1]>0
    return dict(zip(five,co))
def places(m): return [(j,k) for j in range(2,m-2) for k in range(1,m-3) if (j-k)%2==0]
def seven(j,k):
    i=j-k;A0=('A',i);A1=('A',i-2);B=lambda d:('B',j+d);C=lambda d:('C',k+d)
    return [((A1,B(-1),B(0)),{C(0),C(2)}),((A1,B(0),C(0)),{B(-1),C(1)}),((A1,B(0),C(2)),{B(-1),C(3)}),((A1,B(2),C(3)),{B(3),C(2)}),
            ((A0,C(0),C(1)),{B(0),B(2)}),((B(0),C(0),C(1)),{A1,A0}),((B(2),B(3),C(3)),{A1,A0})]
def kernel(rows):
    keys=sorted({k for r in rows for k in r});n=len(rows)
    M=[[Fraction(r.get(k,0)) for r in rows] for k in keys];piv=[];r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r];z=M[r][c];M[r]=[a/z for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: f=M[i][c];M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
    free=[c for c in range(n) if c not in piv]
    return [[(-M[piv.index(c)][f] if c in piv else Fraction(int(c==f))) for c in range(n)] for f in free]
if __name__=='__main__':
    for m,M in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]:
        q,X,K=sphere(m,M);adj=folds(X,K)
        E={frozenset(e) for t in K for e in itertools.combinations(t,2)};V=len({v for t in K for v in t})
        seen=set();ok=0;pl=places(m)
        for j,k in pl:
            rows=[]
            for s,o in seven(j,k):
                f=frozenset(s);assert set(adj[f])==o,(m,j,k,s,adj.get(f));assert f not in seen;seen.add(f)
                x,y=adj[f];rows.append(relation(X,s,x,y))
            ker=kernel(rows);assert len(ker)==1
            assert all(a>0 for a in ker[0]) or all(a<0 for a in ker[0]); ok+=1
        assert ok==(m-4)**2//2
        print('m',m,'M',M,'q',q,'V,E,F',V,len(E),len(K),'places',ok,'distinct folds',len(seen),flush=True)
