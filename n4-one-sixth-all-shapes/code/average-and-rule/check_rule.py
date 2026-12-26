# Exact test of the equations behind the equality rule, on real shapes (12-corner list, random subsets of 9 corners) and integer vectors.
import subprocess,random,re,itertools
from fractions import Fraction
from math import lcm
comb=itertools.combinations
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
random.seed(7)
p=subprocess.Popen("xz -dc /home/claude/round-15/dl/neighborly12_4inscribed.txt.xz | head -40000 | shuf -n 25 --random-source=<(yes)",shell=True,stdout=subprocess.PIPE,text=True,executable='/bin/bash')
stats=dict(maps=0,u_indep=0,remove=0,static=0,nonneg=0,fail=0,holes=0)
for line in p.stdout:
    fr=[Fraction(x) for x in re.findall(r'-?\d+(?:/\d+)?',line.split(':',1)[1])]
    rows=[]
    for i in range(0,len(fr),4):
        q=fr[i:i+4]; L=lcm(*[x.denominator for x in q]); rows.append([int(x*L) for x in q]+[L])
    idx=random.sample(range(12),9); X=[rows[i] for i in idx]; n=9
    chi={S:sg(det([X[i] for i in S])) for S in comb(range(n),5)}
    def side(t,e):
        S=tuple(sorted(t+(e,))); return chi[S]*(-1)**(4-S.index(e))
    def surf(A): # {tetrahedron: orientation}
        K={}
        for t in comb(A,4):
            x={side(t,e) for e in A if e not in t}
            if len(x)==1: K[t]=x.pop()
        return K
    full=tuple(range(n)); K=surf(full); Kv={v:surf(tuple(i for i in full if i!=v)) for v in full}
    for _ in range(8):
        C=[[random.randint(-10**4,10**4) for _ in range(4)] for _ in range(n)]
        cd={t:det([C[i] for i in t]) for t in comb(range(n),4)}
        def counts(K,u):
            A=[0]*5; q=0
            for t,o in K.items():
                D=cd[t]; s=o*sg(D); q+=s<0
                neg=sum(1 for k in range(4) if sg(det([u if j==k else C[t[j]] for j in range(4)]))*sg(D)<0); A[neg]+=s
            return A,q
        U=[[random.randint(-10**5,10**5) for _ in range(4)] for _ in range(2)]
        a=[counts(K,u) for u in U]; stats['maps']+=1
        A,q=a[0]; ok=(a[0]==a[1]) and A[0]==A[4] and A[1]==A[3]; stats['u_indep']+=ok
        nn=2*A[1]+q>=0; W=0; ok2=True
        for v in full:
            B,qb=counts(Kv[v],U[0]); g0=g1=dq=0
            for T,o in Kv[v].items():
                if T in K: continue
                stats['holes']+=1
                S=tuple(sorted(T+(v,))); l={i:(-1)**S.index(i)*sg(cd[tuple(j for j in S if j!=i)])*chi[S] for i in S}
                pos=sum(x>0 for x in l.values()); g0+=(pos==5)-(pos==0); g1+=(pos>=4)-(pos<=1); dq+=l[v]>0
                a4=sum(l[i]>0 for i in T); W+=(a4==4)-(a4==0)
            qv=sum(1 for t,o in K.items() if v in t and o*sg(cd[t])<0)
            ok2&= A[0]-B[0]==g0 and A[1]-B[1]==g1 and qb==q-qv+dq; nn&=2*B[1]+qb>=0
        stats['remove']+=ok2; stats['static']+=(W==4*A[0]+A[1]); stats['nonneg']+=nn
print(stats)
