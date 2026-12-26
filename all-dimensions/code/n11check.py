# fresh check of the 11-monomial example by Bihan's facet formula (Theorem A of arXiv:2610.29808), whole numbers only
import json,itertools,random
from fractions import Fraction as Fr
e=json.load(open('small_exact_11.json'))['11']; A=e['X']; C=e['C']; n=5; N=11
def det(M):
    M=[r[:] for r in M]; m=len(M); s=1; prev=1
    for k in range(m-1):
        if M[k][k]==0:
            for i in range(k+1,m):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,m):
            for j in range(k+1,m): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
UA=all(det([[1]+A[i] for i in S])!=0 for S in itertools.combinations(range(N),6))
UC=all(det([C[i] for i in S])!=0 for S in itertools.combinations(range(N),5))
fac=[]
for S in itertools.combinations(range(N),5):
    si={sg(det([[1]+A[i] for i in S]+[[1]+A[j]])) for j in range(N) if j not in S}
    if len(si)==1: fac.append((S,si.pop()))
V=len({i for S,_ in fac for i in S})
res=[]
for _ in range(200):
    u=[random.randint(-10**6,10**6) for _ in range(5)]; d=0
    for S,eps in fac:
        D=det([C[i] for i in S]); ok=True
        for k in range(5):
            M=[C[i] for i in S]; M[k]=u
            if sg(det(M))*sg(D)<=0: ok=False;break
        if ok: d+=sg(D)*eps
    res.append(d)
print("UA",UA,"UC",UC,"facets",len(fac),"vertices",V,"degrees over 200 directions",set(res))
