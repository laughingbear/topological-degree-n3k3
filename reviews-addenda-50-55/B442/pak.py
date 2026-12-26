import random,sys
from fractions import Fraction as F
from itertools import combinations
def solve(A,b):
    m=len(A);n=len(A[0]);T=[A[i][:]+[int(i==r) for r in range(m)]+[b[i]] for i in range(m)];B=[n+i for i in range(m)]
    T.append([sum(T[i][j] for i in range(m)) if j<n or j==n+m else 0 for j in range(n+m+1)]);D=1
    while True:
        c=next((j for j in range(n) if T[m][j]>0),None)
        if c is None:break
        r=None
        for i in range(m):
            if T[i][c]>0:
                if r is None:r=i;continue
                u=T[i][-1]*T[r][c];v=T[r][-1]*T[i][c]
                if u<v or(u==v and B[i]<B[r]):r=i
        p=T[r][c];R=T[r]
        for i in range(m+1):
            if i!=r:
                f=T[i][c];T[i]=[(x*p-f*y)//D for x,y in zip(T[i],R)]
        B[r]=c;D=p
    return T[m][-1]==0
def circle(rs): # rs: three members, each list of 3 (name,ray); definition
    A=[[0]*18 for _ in range(9)]
    names=[{n for n,_ in t} for t in rs]
    for i in range(3):
        for w,(nm,r) in enumerate(rs[i]):
            for col,d,sg,o in((3*i+w,i,1,(i+1)%3),(9+3*i+w,(i+2)%3,-1,(i+2)%3)):
                for e in range(4):
                    if d==0:A[e][col]+=sg*r[e];A[4+e][col]+=sg*r[e]
                    if d==1:A[e][col]-=sg*r[e]
                    if d==2:A[4+e][col]-=sg*r[e]
                if nm not in names[o]:A[8][col]=1
    return solve(A,[0]*8+[1])
def cross(a,b):
    A=[[0]*6 for _ in range(5)];na={n for n,_ in a};nb={n for n,_ in b}
    for w in range(3):
        for e in range(4):A[e][w]=a[w][1][e];A[e][3+w]=-b[w][1][e]
        A[4][w]=int(a[w][0] not in nb);A[4][3+w]=int(b[w][0] not in na)
    return solve(A,[0,0,0,0,1])
def pak(m,P,R,q):
    B={j:(('B',j),(1,-P[j],0,q**(2*j-1))) for j in range(1,m+1)}
    C={k:(('C',k),(1,R[k],q**(2*k),0)) for k in range(1,m+1)}
    s=2*m
    A={i:(('A',i),(0,0,q**s,q**(2*i+s))) for i in range(-m,m+1)}
    return A,B,C
def checks(m,P,R,q):
    c={k:F(q**(2*k),R[k]) for k in R};ga={k:F(1,R[k]) for k in R};b={j:F(q**(2*j-1),P[j]) for j in P}
    M1=all(ga[k]>=ga[l] for k in R for l in R if c[k]<c[l])
    dep=set();sign=True
    for j in P:
        for k in R:
            if (j-k)%2==0:
                t=F(q)**(2*(j-k));sign&=b[j]<c[k]*t;dep.add(sum(b[j]/t<c[l]<=c[k] for l in R))
    return M1,sign,dep
def claimtest(m,P,R,q,cap=10**9):
    A,B,C=pak(m,P,R,q);tot=no=0;ex=None
    mem=lambda j,k:[A[j-k],B[j],C[k]]
    L=[(j,k) for j in P for k in R if (j-k)%2==0]
    for (j,k) in L:
        for (j2,k2) in L:
            if j2-k2==j-k and k2>k:
                for (jj,k3) in L:
                    if jj==j and j-k3<j-k and k3<=k2-1:
                        tot+=1
                        if not circle([mem(j,k),mem(j2,k2),mem(j,k3)]):no+=1;ex=ex or((j,k),(j2,k2),(j,k3))
    return tot,no,ex
random.seed(5)
print('selftest: Pak standard')
for m in range(4,9):
    M=1;q=4*(M+m);P={j:M+j for j in range(1,m+1)};R=dict(P)
    A,B,C=pak(m,P,R,q);L=[[A[j-k],B[j],C[k]] for j in P for k in R if (j-k)%2==0]
    cr=sum(cross(a,b) for a,b in combinations(L,2)) if m<8 else '-'
    print(m,'members',len(L),'crossings',cr,'M1,b<ct,depths',checks(m,P,R,q),'claim paths total,notcircle',claimtest(m,P,R,q)[:2],flush=True)
print('free P, R in [2,q/4]')
for m in (4,5,6):
    q=4*(1+m)*2
    for kind in ('R nondecr','R random','R decreasing'):
        res=[0,0,0,0,0];ex=None;deps=set();sg=True
        for rep in range(6 if m<6 else 3):
            P={j:random.randint(2,q//4) for j in range(1,m+1)};v=[random.randint(2,q//4) for _ in range(m)]
            if kind=='R nondecr':v.sort()
            if kind=='R decreasing':v=sorted(random.sample(range(2,q//4+1),m),reverse=True)
            R={k:v[k-1] for k in range(1,m+1)}
            M1,s,d=checks(m,P,R,q);res[0]+=1;res[1]+=M1;sg&=s;deps|=d
            t,no,e=claimtest(m,P,R,q);res[2]+=t;res[3]+=no
            A,B,C=pak(m,P,R,q);L=[[A[j-k],B[j],C[k]] for j in P for k in R if (j-k)%2==0]
            res[4]+=sum(cross(a,b) for a,b in combinations(L,2))
            if no:ex=ex or(P,R,e)
        print(m,kind,'positions,M1 true,paths,not circle,crossings',res,'b<ct',sg,'depths',deps,ex,flush=True)
