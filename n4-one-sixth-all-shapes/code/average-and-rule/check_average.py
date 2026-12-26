# Separate exact test of the inequality at every size s (random integer points, missing edges allowed):
#   8 d_s + 2 a_s - s (a_s - a_{s-1}) <= s(s-1) - 3s + (s-4) m_s - s m_{s-1}
# d_s, a_s, m_s = averages over ALL subsets of s corners of: degree; signed number of tetrahedra with exactly one negative coefficient; missing edges.
# Surfaces are found here from integer normal vectors, degrees by solving linear systems with fractions.
import random,sys
from fractions import Fraction as Fr
from itertools import combinations as comb
def solve(A,b): # A 4x4 columns, exact Gauss
    M=[[Fr(A[j][i]) for j in range(4)]+[Fr(b[i])] for i in range(4)]
    for c in range(4):
        p=next(r for r in range(c,4) if M[r][c]!=0); M[c],M[p]=M[p],M[c]; q=M[c][c]; M[c]=[x/q for x in M[c]]
        for r in range(4):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[i][4] for i in range(4)]
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def normal(a,b,c): # n.x = det(a,b,c,x)
    out=[]
    for k in range(4):
        i=[j for j in range(4) if j!=k]; out.append((-1)**(3+k)*det3([a[j] for j in i],[b[j] for j in i],[c[j] for j in i]))
    return out
dot=lambda x,y:sum(p*q for p,q in zip(x,y))
random.seed(int(sys.argv[1])); done=viol=0; miss=0; tight=None; nonconv=0; nonindep=0; sumviol=0
while done<int(sys.argv[2]):
    n=random.choice((8,9,10)); kind=random.random()
    if kind<.5: X=[]; 
    else: X=[]
    while len(X)<n:
        v=[random.gauss(0,1) for _ in range(4)]; r=sum(x*x for x in v)**.5
        X.append([round(20000*x/r) for x in v])
    if kind<.4: # near a moment-type curve on the sphere: many edges
        import math
        ts=sorted(random.uniform(0,2*math.pi) for _ in range(n)); X=[[round(20000*f) for f in (math.cos(t),math.sin(t),math.cos(2*t),math.sin(2*t))] for t in ts]
    H={}; bad=False
    for t in comb(range(n),4):
        a,b,c,d=(X[i] for i in t); s=lambda p,q:[x-y for x,y in zip(p,q)]
        N=normal(s(b,a),s(c,a),s(d,a)); k=dot(N,a); H[t]=[(lambda z:(z>0)-(z<0))(dot(N,X[e])-k) for e in range(n)]
        if any(H[t][e]==0 for e in range(n) if e not in t): bad=True
    if bad: continue
    C=[[random.randint(-3000,3000) for _ in range(4)] for _ in range(n)]
    if kind<.4: C=[[(-1)**i*round(3000*f) for f in (1,ts[i],ts[i]**2,ts[i]**3)] for i in range(n)]
    u=[random.randint(-10**5,10**5) for _ in range(4)]
    val={}
    for t in comb(range(n),4):
        D=dot(normal(C[t[0]],C[t[1]],C[t[2]]),C[t[3]])
        if D==0: bad=True; break
        co=solve([C[i] for i in t],u); val[t]=((D>0)-(D<0),sum(x<0 for x in co)) if all(x!=0 for x in co) else None
        if val[t] is None: bad=True; break
    if bad: continue
    avg={}; ok=True
    for s in range(5,n+1):
        d=a1=a3=m=cnt=0
        for R in comb(range(n),s):
            E=set(); dd=aa=0
            for t in comb(R,4):
                x={H[t][e] for e in R if e not in t}
                if len(x)==1:
                    o=x.pop(); sg,k=val[t]; dd+=o*sg*(k==0); aa+=o*sg*(k==1); a3+=o*sg*(k==3); E|=set(comb(t,2))
            if len({i for e in E for i in e})<s: ok=False
            d+=dd; a1+=aa; m+=s*(s-1)//2-len(E); cnt+=1
        nonindep+=a1!=a3; avg[s]=(Fr(d,cnt),Fr(a1,cnt),Fr(m,cnt))
    if not ok: nonconv+=1; continue
    done+=1; miss+=avg[n][2]>0
    for sgn in (1,-1):
        for s in range(6,n+1):
            d,a,m=avg[s]; a0,m0=avg[s-1][1:]; d*=sgn;a*=sgn;a0*=sgn
            sl=s*(s-1)-3*s+(s-4)*m-s*m0-(8*d+2*a-s*(a-a0)); viol+=sl<0; tight=sl if tight is None else min(tight,sl)
print('maps',done,'with missing edges',int(miss),'violations',viol,'smallest slack',tight,'A1 differs from A3:',nonindep)
