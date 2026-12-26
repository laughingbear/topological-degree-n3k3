# Second, separate check: put all points on the round 3-sphere (exact rational points) and test each member with one plane:
# the witness (a linear function on R^4 plus constant) must be 0 on the three corners and > 0 on ALL other points.
import sys, io, contextlib
from fractions import Fraction as F
src=open(__file__.replace('on_round_sphere','two_lines_nested')).read(); g={}
with contextlib.redirect_stdout(io.StringIO()): exec(src,g)
cols,tv,hubs,fam=g['cols'],g['tv'],g['hubs'],g['fam']
pts=[(s,F(0),F(0)) for s in cols]+[(F(0),t,F(1)) for t in tv]+[h[3] for h in hubs]
nc,nr=len(cols),len(tv)
def up(p): q=sum(a*a for a in p); return tuple(2*a/(q+1) for a in p)+((q-1)/(q+1),)
X=[up(p) for p in pts]; assert all(sum(a*a for a in x)==1 for x in X) and len(set(X))==len(X)
good=0
for q,i,j in fam:
    x,y,z=hubs[q][3]; s,t=cols[i],tv[j]
    A=(1-z)*s-x; B=z*t-y; C=x*x+y*y+z*z-z-s*x-t*y; lo,hi=cols[i-1],cols[i+1]
    e=sorted(((-C-B*tv[j-1])/A,(-C-B*tv[j+1])/A)); lo=max(lo,e[0]); hi=min(hi,e[1])
    for r,hh in enumerate(hubs):
        if r==q: continue
        a,b,c=hh[3]; k=((1-c)*s-a)-(c*t-b)*A/B; c0=(a*a+b*b+c*c-c-s*a-t*b)-(c*t-b)*C/B
        if k>0: lo=max(lo,-c0/k)
        else: hi=min(hi,-c0/k)
    S=(lo+hi)/2; T=(-C-A*S)/B
    # sphere |p|^2 - u.p + e: in sphere coordinates (X1..X4): p = X123/(1-X4), |p|^2=(1+X4)/(1-X4)
    u=(s+S,t+T,1+s*S-t*T); e0=s*S; f=lambda v:(1+v[3])-(u[0]*v[0]+u[1]*v[1]+u[2]*v[2])+e0*(1-v[3])
    tr={i,nc+j,nc+nr+q}; vals=[f(v) for v in X]
    good+=all((v==0) if k in tr else (v>0) for k,v in enumerate(vals))
print('points on the round sphere',len(X),'members',len(fam),'certified by a supporting plane',good)
