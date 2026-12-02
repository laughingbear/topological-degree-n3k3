# Real maps, exact integer arithmetic, independent of the SAT encoder (uses the published verify/exact.py of addendum 9).
# For U = {-2,0,1,3} (y=0, x=1, Z={3,-2}) checks on random maps C (general) and on lifted point configurations:
#  (I)  4 S(U) = Qy + Qx + 2 B3 + 2 B-2           (S by the twist-cost formula, w by definition)
#  (II) Qy <= 2V-11-e3, Qx <= 2V-11-e-2, B3 <= V-6+e3, B-2 <= V-6+e-2     (e3 = [s{0,1,2,3}=s{0,1,3,4}], e-2 = [s{0,1,-3,-2}=s{0,1,-2,-1}])
#  (III) on lifted configurations (U a half-space set of C^(U)):  |S(U)| <= 4b-6
import sys, random, itertools
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from exact import Map, det4, sgn, lift_points
def pieces(C, V, rng):
    m=lambda k:k%V; y,x,z1,z2=0,1,3,m(-2); Z=[z1,z2]; U=[y,x,z1,z2]
    M=Map(C); cache={}
    def w(u,N):
        N=frozenset(N)
        if (u,N) not in cache: cache[(u,N)]=M.negate(N).w({u},rng)
        return cache[(u,N)]
    Qy=sum(w(y,N) for N in ([],[x],Z,[x]+Z)); Qx=sum(w(x,N) for N in ([],[y],Z,[y]+Z))
    B3=w(z1,[z2])+w(z1,[y,x]); Bm=w(z2,[])+w(z2,[y,x,z1])
    S=M.S(U,rng); S2=M.deg(rng)-M.negate(U).deg(rng)
    s=lambda *t: sgn(det4([C[m(k)] for k in t]))
    e3=int(s(0,1,2,3)==s(0,1,3,4)); em=int(s(0,1,-3,-2)==s(0,1,-2,-1))
    return S,S2,Qy,Qx,B3,Bm,e3,em
def run(V, n, lifted, seed):
    rng=random.Random(seed); b=(V-3)//2; stats=dict(n=0,fail=0,eqQy=0,eqQx=0,eqB3=0,eqBm=0,maxS=-99,minS=99)
    while stats['n']<n:
        if lifted:
            P=[tuple(rng.randint(-40,40) for _ in range(3)) for _ in range(V)]; C=lift_points(P)
        else:
            C=[tuple(rng.randint(-40,40) for _ in range(4)) for _ in range(V)]
        if any(det4([C[k] for k in S4])==0 for S4 in itertools.combinations(range(V),4)): continue
        S,S2,Qy,Qx,B3,Bm,e3,em=pieces(C,V,rng); stats['n']+=1
        ok = (S==S2) and (4*S==Qy+Qx+2*B3+2*Bm) and abs(Qy)<=2*V-11-e3 and abs(Qx)<=2*V-11-em and abs(B3)<=V-6+e3 and abs(Bm)<=V-6+em
        if lifted: ok = ok and abs(S)<=4*b-6
        if not ok: stats['fail']+=1; print('FAIL', V, C, S,S2,Qy,Qx,B3,Bm,e3,em)
        stats['eqQy']+=Qy==2*V-11-e3; stats['eqQx']+=Qx==2*V-11-em; stats['eqB3']+=B3==V-6+e3; stats['eqBm']+=Bm==V-6+em
        stats['maxS']=max(stats['maxS'],S); stats['minS']=min(stats['minS'],S)
    print(f'V={V} {"lifted points" if lifted else "general maps"}: {stats}', flush=True)
if __name__=='__main__':
    for V in (9,11,13):
        run(V, int(sys.argv[1]), False, V); run(V, int(sys.argv[1]), True, 100+V)
