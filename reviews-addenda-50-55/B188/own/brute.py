# B188: independent check of the averages: every subset is taken separately, surface found again inside the subset, Fractions only.
import random,itertools
from fractions import Fraction as Fr
def det(M):
    n=len(M)
    if n==1:return M[0][0]
    return sum((-1)**k*M[0][k]*det([r[:k]+r[k+1:] for r in M[1:]]) for k in range(n) if M[0][k])
sg=lambda x:(x>0)-(x<0)
def surf(R,X):
    out=[]
    for t in itertools.combinations(R,4):
        s={sg(O(t,e)) for e in R if e not in t}
        if len(s)==1: out.append((t,-s.pop()))
    return out
def run(V,seed,kind):
    global O
    rng=random.Random(seed)
    while True:
        if kind: ts=rng.sample(range(-12,13),V); X=[[t,t*t,t**3,t**4] for t in ts]
        else: X=[[rng.randint(-40,40) for _ in range(4)] for _ in range(V)]
        memo={}
        def O(t,e):
            k=(t,e)
            if k not in memo: memo[k]=det([[X[b][i]-X[t[0]][i] for i in range(4)] for b in t[1:]+(e,)])
            return memo[k]
        if any(O(t,e)==0 for t in itertools.combinations(range(V),4) for e in range(V) if e not in t): continue
        S=surf(range(V),X)
        if len({i for t,_ in S for i in t})==V: break
    C=[[rng.randint(-99,99) for _ in range(4)] for _ in range(V)]
    if kind:
        o=sorted(range(V),key=lambda i:X[i][0])
        for r,i in enumerate(o):
            y=Fr(X[i][0],12); C[i]=[(-1)**r*y**k*(-1 if (k==3 and kind==2) else 1) for k in range(4)]
    u=[rng.randint(-999,999) for _ in range(4)]
    co={}
    for t in itertools.combinations(range(V),4):
        D=det([C[i] for i in t]); assert D
        cs=[sg(det([u if a==b else C[i] for b,i in enumerate(t)]))*sg(D) for a in range(4)]; assert 0 not in cs
        co[t]=(sg(D),sum(c<0 for c in cs))
    st={}
    for s in range(5,V+1):
        n=d=a=m=0
        for R in itertools.combinations(range(V),s):
            S=surf(R,X); n+=1; ed=set()
            for t,o in S:
                g,k=co[t]; d+=g*o*(k==0); a+=g*o*(k==1); ed|=set(itertools.combinations(t,2))
            m+=s*(s-1)//2-len(ed)
        st[s]=(Fr(d,n),Fr(a,n),Fr(m,n))
    worst=None; tot=Fr(0)
    for s in range(6,V+1):
        d,a,m=st[s]; _,a1,m1=st[s-1]
        L=8*d+2*a-s*(a-a1); Rr=s*(s-1)-3*s+(s-4)*m-s*m1
        assert L<=Rr; worst=max(worst or -9,L/Rr); tot+=(d/(s*(s-1))-Fr(1,8))/(s-2)
        assert 8*d/(s*(s-1)*(s-2))<=Fr(1,s-2)+(a/(s*(s-1))-a1/((s-1)*(s-2)))+(m/(s*(s-1))-m1/((s-1)*(s-2)))
    assert tot<=Fr(3,32)
    return worst,tot,{s:str(v[0]) for s,v in st.items()}
for V in (7,8,9):
    for kind in (0,1,2):
        r=[run(V,100*V+i,kind) for i in range(4)]
        print(V,kind,"max ratio",float(max(x[0] for x in r)),"max sum",float(max(x[1] for x in r)),r[0][2],flush=True)
