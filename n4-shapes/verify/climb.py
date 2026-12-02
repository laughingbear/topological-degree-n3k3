import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # bundle folder (works with python3 -I)
# hill climb on real maps (lifted points or general) to make S(U) large, U={-2,0,1,3}; every visited improvement is checked with realchk.pieces
import sys, random, itertools, time
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from exact import Map, det4, sgn, lift_points
from realchk import pieces
V=int(sys.argv[1]); lifted=sys.argv[2]=='lifted'; steps=int(sys.argv[3]); seed=int(sys.argv[4]); sign=int(sys.argv[5]) if len(sys.argv)>5 else 1
rng=random.Random(seed); b=(V-3)//2; m=lambda k:k%V; U=[0,1,3,m(-2)]
def mk(P): return lift_points(P) if lifted else P
def good(C): return all(det4([C[k] for k in S4])!=0 for S4 in itertools.combinations(range(V),4))
def val(P):
    C=mk(P)
    if not good(C): return None
    return sign*Map(C).S(U,rng)
R=60
while True:
    P=[tuple(rng.randint(-R,R) for _ in range(3 if lifted else 4)) for _ in range(V)]
    v=val(P)
    if v is not None: break
best=v; t0=time.time(); fails=0; checked=0; maxpieces=None
for it in range(steps):
    Q=list(P); k=rng.randrange(V); Q[k]=tuple(c+rng.randint(-R//3,R//3) for c in Q[k]) if rng.random()<0.7 else tuple(rng.randint(-R,R) for _ in range(len(Q[k])))
    v=val(Q)
    if v is None: continue
    if v>=best:
        if v>best:
            S,S2,Qy,Qx,B3,Bm,e3,em=pieces(mk(Q),V,rng); checked+=1
            ok=(S==S2) and 4*S==Qy+Qx+2*B3+2*Bm and abs(Qy)<=2*V-11-e3 and abs(Qx)<=2*V-11-em and abs(B3)<=V-6+e3 and abs(Bm)<=V-6+em and (not lifted or abs(S)<=4*b-6)
            if not ok: fails+=1; print('FAIL',Q,S,Qy,Qx,B3,Bm,e3,em,flush=True)
            maxpieces=(S,Qy,Qx,B3,Bm,e3,em)
        P,best=Q,v
print(f'V={V} {"lifted" if lifted else "general"} sign={sign:+d} seed={seed}: best sign*S = {best} (law 4b-6 = {4*b-6}); improvements checked {checked}, fails {fails}; last pieces (S,Qy,Qx,B3,B-2,e3,e-2) = {maxpieces}; bounds Q<= {2*V-11}-e, B<= {V-6}+e; {time.time()-t0:.0f} s',flush=True)
print('MAP',P,flush=True)
