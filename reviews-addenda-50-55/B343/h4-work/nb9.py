# degree statistics of neighbourly 9-corner shapes found by sampling (exact integer determinants)
import random, itertools, json, sys
def det5(M):
    # integer Bareiss
    M=[list(r) for r in M]; n=5; prev=1; sign=1
    for k in range(n-1):
        if M[k][k]==0:
            for r in range(k+1,n):
                if M[r][k]!=0: M[k],M[r]=M[r],M[k]; sign=-sign; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return sign*M[n-1][n-1]
def stats(P):
    n=len(P); deg={}; F=0
    for T in itertools.combinations(range(n),4):
        s=set()
        for x in range(n):
            if x in T: continue
            d=det5([[1]+list(P[i]) for i in T]+[[1]+list(P[x])])
            if d==0: return None
            s.add(d>0)
            if len(s)>1: break
        if len(s)==1:
            F+=1
            for a,b in itertools.combinations(T,2): deg[(a,b)]=deg.get((a,b),0)+1
    if len(deg)!=n*(n-1)//2: return None
    ds=list(deg.values()); return tuple(ds.count(k) for k in range(3,8)) if max(ds)<=7 else None
random.seed(int(sys.argv[1])); seen={}
for trial in range(int(sys.argv[2])):
    P=[];noise=random.choice([0.03,0.08,0.15,0.3,0.5])
    for i in range(9):
        t=random.uniform(-3,3)
        P.append(tuple(int(1000*(t**k+random.uniform(-noise,noise)*(k>1)*3**(k-2))) for k in range(1,5)))
    st=stats(P)
    if st: seen[st]=seen.get(st,0)+1
json.dump([list(k) for k in seen],open("nb9_types.json","w"))
for k,v in sorted(seen.items()): print("E3..E7",k,"found",v)
print(len(seen),"distinct degree vectors")
