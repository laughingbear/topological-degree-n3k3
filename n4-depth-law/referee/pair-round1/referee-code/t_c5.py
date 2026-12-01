# C5 (Proposition A) in EXACT integer arithmetic, from the definitions.
import numpy as np, json, glob, collections
from core import *
rng=np.random.default_rng(55)
def ru(): return [int(v) for v in rng.integers(-10**5,10**5,4)]
def ew(C,T):
    for _ in range(50):
        try: return exact_w(C,T,ru())
        except ValueError: pass
    raise RuntimeError
def pts(V,kind):
    if kind==0: return [[int(v) for v in r] for r in rng.integers(-1000,1000,(V,3))]
    if kind==1:  # near a twisted closed curve, so that large wedge counts occur
        t=2*np.pi*np.arange(V)/V; m=rng.integers(1,4)
        P=np.stack([np.cos(t)*(2+np.cos(m*t+rng.uniform(0,6))),np.sin(t)*(2+np.cos(m*t)),np.sin(m*t+rng.uniform(0,6))],1)+0.4*rng.standard_normal((V,3))
        return [[int(round(1000*v)) for v in r] for r in P]
stat=collections.Counter(); hist=collections.Counter()
# (1) point configurations: link degree vs wedge count at every vertex
for V in range(6,13):
    for it in range(60):
        P=pts(V,min(it%4,1)); C=[p+[-1] for p in P]
        assert ew(C,[])==0; stat['deg(point configuration)=0']+=1
        for v in range(V):
            w=ew(C,[v]); om,_=omega(P,v); hist[(V,om)]+=1
            stat['vertices']+=1; stat['vertices with omega_v != 0']+= om!=0; stat['  of these: w_v == -omega_v  (as stated in RECORD 4.1, lift (P,-1))']+= (om!=0 and w==-om); stat['  of these: w_v == +omega_v']+= (om!=0 and w==om); stat['w_v == +omega_v (all vertices)']+= w==om
# (2) half-space pairs: the four identities and the degree formula, all distances incl. 1 and 2
for V in range(6,13):
    for it in range(60):
        P=pts(V,min(it%5,1)); y=0; x=1+it%(V//2)
        X,Y=P[x],P[y]
        C=[p+[-1] for p in P]; C[x]=[-c for c in X]+[1]; C[y]=[-c for c in Y]+[1]
        Cx=[r[:] for r in C]; Cx[x]=[-c for c in Cx[x]]
        Cy=[r[:] for r in C]; Cy[y]=[-c for c in Cy[y]]
        Zx=[p[:] for p in P]; Zx[x]=[2*Y[i]-X[i] for i in range(3)]      # X replaced by X*
        Zy=[p[:] for p in P]; Zy[y]=[2*X[i]-Y[i] for i in range(3)]      # Y replaced by Y*
        d=ew(C,[]); wx,wy,wxy=ew(C,[x]),ew(C,[y]),ew(C,[x,y])
        stat['hs configurations']+=1
        stat['deg = w_x+w_y-w_xy (A2)']+= d==wx+wy-wxy
        stat['w_y(C) = +omega_y(Z^{X*})   (as stated)']+= wy==omega(Zx,y)[0]; stat['w_y(C) = -omega_y(Z^{X*})   (corrected sign)']+= wy==-omega(Zx,y)[0]; stat['   ... cases with omega_y(Z^{X*}) != 0']+= omega(Zx,y)[0]!=0
        stat['w_y(C^(x)) = +omega_y(Z)   (as stated)']+= ew(Cx,[y])==omega(P,y)[0]; stat['w_y(C^(x)) = -omega_y(Z)   (corrected sign)']+= ew(Cx,[y])==-omega(P,y)[0]; stat['   ... cases with omega_y(Z) != 0']+= omega(P,y)[0]!=0
        stat['w_x(C) = +omega_x(Z^{Y*})   (as stated)']+= wx==omega(Zy,x)[0]; stat['w_x(C) = -omega_x(Z^{Y*})   (corrected sign)']+= wx==-omega(Zy,x)[0]; stat['   ... cases with omega_x(Z^{Y*}) != 0']+= omega(Zy,x)[0]!=0
        stat['w_x(C^(y)) = +omega_x(Z)   (as stated)']+= ew(Cy,[x])==omega(P,x)[0]; stat['w_x(C^(y)) = -omega_x(Z)   (corrected sign)']+= ew(Cy,[x])==-omega(P,x)[0]; stat['   ... cases with omega_x(Z) != 0']+= omega(P,x)[0]!=0
        stat['deg = +omega_x(Z)+omega_y(Z)+w_xy(C)']+= d==omega(P,x)[0]+omega(P,y)[0]+wxy; stat['deg = -omega_x(Z)-omega_y(Z)+w_xy(C)  (corrected sign)']+= d==-omega(P,x)[0]-omega(P,y)[0]+wxy
        stat['w_y(C^(x)) = w_y - w_xy (A1 on link)']+= ew(Cx,[y])==wy-wxy
# (3) the authors' one-sided extremal examples (points with omega_y(Z)=omega_y(Z^{X*})=b) through MY code
for fn in sorted(glob.glob(PKG+'/data/aff2_*_one_*.json')):
    dist=int(fn.split('_')[-3])
    for Pl,s in json.load(open(fn)):
        P=[[int(round(1e6*v)) for v in r] for r in Pl]; V=len(P); b=bof(V)
        # authors' labelling: x=0, y=dist
        x,y=0,dist; X,Y=P[x],P[y]; Zx=[p[:] for p in P]; Zx[x]=[2*Y[i]-X[i] for i in range(3)]
        C=[p+[-1] for p in P]; C[x]=[-c for c in X]+[1]; C[y]=[-c for c in Y]+[1]
        Cx=[r[:] for r in C]; Cx[x]=[-c for c in Cx[x]]
        o1,p1=omega(P,y); o2,p2=omega(Zx,y)
        stat[f'authors one-sided ex. V={V} dist={dist}: omega_y(Z),omega_y(Z^X*),w_y(C^x),w_y(C) = {(o1,o2,ew(Cx,[y]),ew(C,[y]))}, patterns {p1} {p2}']+=1
for k,v in stat.items(): print(f"{v:6d}  {k}")
print("distribution of omega_v over tested vertices (V,omega):count ->",dict(sorted(hist.items())))
# (F)
n=0;ok=0
for it in range(200000//1000):
    Q=rng.standard_normal((1000,5,3)); X,Y,A,B,P=[Q[:,i] for i in range(5)]; Xs=2*Y-X
    def cross_wedge(P0,P1):   # does open segment P0P1 cross W_y = {Y - s(A-Y) - t(B-Y)} ?
        a=A-Y; a2=B-Y; n_=np.cross(a,a2); h0=np.einsum('ij,ij->i',n_,P0-Y); h1=np.einsum('ij,ij->i',n_,P1-Y)
        lam=h0/(h0-h1); q=(P0+lam[:,None]*(P1-P0))-Y
        M=np.stack([-a,-a2,n_],2); co=np.linalg.solve(M,q[...,None])[...,0]
        return (h0*h1<0)&(co[:,0]>0)&(co[:,1]>0)
    e=Y-X; e/=np.linalg.norm(e,axis=1)[:,None]
    pr=lambda R:(R-X)-np.einsum('ij,ij->i',R-X,e)[:,None]*e
    # p in -K_y  <=>  pr(P) = -(al pr(A) + be pr(B)), al,be>0 (inside the plane orthogonal to e)
    pa,pb,pp=pr(A),pr(B),pr(P)
    M=np.stack([pa,pb,e],2); co=np.linalg.solve(M,(-pp)[...,None])[...,0]
    inK=(co[:,0]>0)&(co[:,1]>0)
    c1=cross_wedge(P,X); c2=cross_wedge(P,Xs)
    n+=1000; ok+=int(((c1.astype(int)+c2.astype(int))==inK.astype(int)).sum())
print(f"(F): #[PX crosses W_y]+#[PX* crosses W_y] == [p in -K_y] in {ok} of {n} samples")
