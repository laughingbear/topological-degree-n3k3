# Real maps, exact (published verify/exact.py): identity 4S = sum_j Q_j + 2 sum_z B_z and the per-piece bounds L1-L3 + coupling, U = block + far vertices
import sys, random, itertools, math
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))  # exact.py (copy of addendum 9's)
from exact import Map, det4, sgn, lift_points
def sg(C,V,*t): return sgn(det4([C[x%V] for x in t]))
def run(V,K,Z,C,rng):
    n=V-4; l=len(K); k=len(Z); M=Map(C); U=K+Z; cache={}
    def w(u,N):
        N=frozenset(x%V for x in N)
        if (u,N) not in cache: cache[(u,N)]=M.negate(N).w({u%V},rng)
        return cache[(u,N)]
    Q={}
    for j,y in enumerate(K):
        L=K[:j]; R=K[j+1:]; Q[j+1]=w(y,L)+w(y,R)+w(y,L+Z)+w(y,R+Z)
    B={}
    for i,z in enumerate(Z):
        after=Z[i+1:]; B[z]=w(z,after)+w(z,[u for u in U if u!=z and u not in after])
    S=M.S([u%V for u in U],rng)
    ok = 4*S==sum(Q.values())+2*sum(B.values())
    c=math.ceil((l-2)/2); base=2*c+2*(n-l+2-2*k)+2*k
    e1=sum(sg(C,V,K[0],K[1],z-1,z)==sg(C,V,K[0],K[1],z,z+1) for z in Z); el=sum(sg(C,V,K[-2],K[-1],z-1,z)==sg(C,V,K[-2],K[-1],z,z+1) for z in Z)
    ok &= abs(Q[1])<=base-e1 and abs(Q[l])<=base-el
    for j in range(2,l):
        inner=max(0,l-j-2)+max(0,j-3); ok &= abs(Q[j]) <= ((n+1-k-inner) if k else 2*math.ceil((n-inner)/2))
    for z in Z:
        d=sum(sg(C,V,K[i],K[i+1],z-1,z)!=sg(C,V,K[i],K[i+1],z,z+1) for i in range(l-1)); ok &= abs(B[z])<=V-3-k-d
    return ok, S
if __name__=='__main__':
    rng=random.Random(3); tot=bad=0; mx=0
    for V,K,Z in [(9,[0,1,2],[]),(9,[0,1,2],[6]),(11,[0,1,2],[6]),(11,[0,1,2,3],[7]),(13,[0,1,2,3],[8]),(13,[0,1,2],[5,9]),(13,[0,1,2,3,4],[]),(11,[0,1,2],[5,8])]:
        for t in range(int(sys.argv[1])):
            lifted=t%2
            while True:
                C=lift_points([tuple(rng.randint(-50,50) for _ in range(3)) for _ in range(V)]) if lifted else [tuple(rng.randint(-50,50) for _ in range(4)) for _ in range(V)]
                if all(det4([C[q] for q in S4])!=0 for S4 in itertools.combinations(range(V),4)): break
            ok,S=run(V,K,Z,C,rng); tot+=1; bad+= (not ok); mx=max(mx,abs(S))
        print(f'V={V} K={K} Z={Z}: maps so far {tot}, failures {bad}', flush=True)
    print('total',tot,'failures',bad)
