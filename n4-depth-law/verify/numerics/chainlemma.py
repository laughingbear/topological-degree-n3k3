# Checks for the distance-2 chain argument.  M = origin.  Coordinates (e; alpha, beta): Pi_x = {beta=0} (plane M,X,A'), Pi_y = {alpha=0} (plane M,Y,B),
# alpha>0 on the A'-side of Pi_y, beta>0 on the B-side of Pi_x.  phi = e/alpha on Pi_x, psi = e/beta on Pi_y.  h = handedness of (e, f_x, f_y).
import numpy as np, collections
rng=np.random.default_rng(77); res=collections.Counter()
def setup():
    X,Y,M,B,A=rng.standard_normal((5,3)); X-=M;Y-=M;B-=M;A-=M
    nx=np.cross(-X,A-X); ny=np.cross(B-Y,-Y)                 # n_x=(M-X)x(A'-X), n_y=(B-Y)x(M-Y)
    if not (ny@(A-Y)<0 and nx@(B-X)>0): return None          # same-sign convention: A' on the negative side of Pi_y, B on the positive side of Pi_x
    e=np.cross(nx,ny); fx=A-(A@e)/(e@e)*e*0; 
    # basis: e along lambda*, fx in Pi_x pointing to the A' side of Pi_y, fy in Pi_y pointing to the B side of Pi_x
    fx=np.cross(nx,e); fx*=np.sign(-(ny@fx)); fy=np.cross(ny,e); fy*=np.sign(nx@fy)
    T=np.linalg.inv(np.array([e,fx,fy]).T); co=lambda P:T@P
    return X,Y,B,A,nx,ny,co,np.sign(np.linalg.det(np.array([e,fx,fy])))
def inw(Z,U,U2): s=rng.exponential(1,2); return Z-s[0]*(U-Z)-s[1]*(U2-Z)
n=0
while n<60000:
    S=setup()
    if S is None: continue
    X,Y,B,A,nx,ny,co,h=S; n+=1
    cX,cY,cB,cA=co(X),co(Y),co(B),co(A)
    res['coordinates of A=(.,+,0), B=(.,0,+)']+= (cA[1]>0 and abs(cA[2])<1e-9 and cB[2]>0 and abs(cB[1])<1e-9)
    phiA,phiX,psiB,psiY=cA[0]/cA[1],cX[0]/cX[1],cB[0]/cB[2],cY[0]/cY[2]
    res['h*alpha_X*(phi_A-phi_X)>0']+= h*cX[1]*(phiA-phiX)>0; res['h*beta_Y*(psi_B-psi_Y)<0']+= h*cY[2]*(psiB-psiY)<0
    # odd edge: a segment through a point c of W_y, from the (+,+) quadrant to the (-,-) quadrant
    c=inw(Y,B,np.zeros(3)); d=rng.standard_normal(3); P1,P2=c-rng.exponential(1)*d,c+rng.exponential(1)*d
    q1,q2,cc=co(P1),co(P2),co(c)
    if q1[1]>0 and q1[2]>0 and q2[1]<0 and q2[2]<0:
        typ='a' if cc[2]<0 else "b'"; res[('odd edge type',typ,'h*(psi_c-psi_B) sign',int(np.sign(h*(cc[0]/cc[2]-psiB))),'slope increases',bool(q2[2]/q2[1]>q1[2]/q1[1]))]+=1
        # perspectivity through the end point Q=P2: e_Q = alpha_Q*phi + beta_Q*psi for the line
        t=q1[2]/(q1[2]-q2[2]); px=q1+t*(q2-q1); res['perspectivity e_Q=alpha_Q*phi+beta_Q*psi']+= abs(q2[0]-q2[1]*px[0]/px[1]-q2[2]*cc[0]/cc[2])<1e-7*(1+abs(q2[0])); res['odd edges tested']+=1
    # even edge: a segment through a point d of W_x, from (-,-) to (+,+)
    dd=inw(X,np.zeros(3),A); d=rng.standard_normal(3); P1,P2=dd-rng.exponential(1)*d,dd+rng.exponential(1)*d
    q1,q2,cd=co(P1),co(P2),co(dd)
    if q1[1]<0 and q1[2]<0 and q2[1]>0 and q2[2]>0:
        typ='b' if cd[1]<0 else "a'"; res[('even edge type',typ,'h*(phi_d-phi_A) sign',int(np.sign(h*(cd[0]/cd[1]-phiA))),'slope increases',bool(q2[2]/q2[1]>q1[2]/q1[1]))]+=1
for k,v in sorted(res.items(),key=str): print(v,k)
print('configurations',n)
# the linear-algebra lemma: multipliers
bad=0
for trial in range(2000):
    b=rng.integers(1,7); nn=2*b-1; r=rng.exponential(1,nn)+0.05; t=rng.standard_normal(nn)
    Mi=np.ones(nn+2); 
    for i in range(2,nn+1): Mi[i]=Mi[i-1]*(r[i-2]/r[i-1]) if i%2==0 else Mi[i-1]      # M_{2j}=(r_{2j-1}/r_{2j})M_{2j-1}; M_{2j+1}=M_{2j}
    Mi[nn+1]=0; Ni=np.array([0]+[r[i-1]*Mi[i] for i in range(1,nn+1)])
    G=lambda k: sum(r[i-1]*t[i-1] for i in range(1,k+1)); Sx=lambda k: sum(t[i-1] for i in range(k,nn+1))
    tot=sum((Mi[k]-Mi[k+1])*G(k) for k in range(1,nn+1,2))-sum((Ni[k]-Ni[k-1])*Sx(k) for k in range(1,nn+1,2))
    bad+= abs(tot)>1e-8*(1+np.abs(t).sum()*r.sum())
print('identity sum mu_k G_k - sum n_k S_k = 0 fails in',bad,'of 2000 random (r,t)')
# the referee's short proof (round 2): D_i := G_{i-1} + r_i S_i = G_i + r_i S_{i+1}; check both step identities exactly
from fractions import Fraction
import random
R=random.Random(5); bad=0
for trial in range(3000):
    n=2*R.randint(1,8)-1; r=[Fraction(R.randint(1,99),R.randint(1,99)) for _ in range(n)]; T=[Fraction(R.randint(-99,99),R.randint(1,99)) for _ in range(n)]
    G=lambda k: sum(r[i]*T[i] for i in range(k)); S=lambda k: sum(T[i] for i in range(k-1,n))      # 1-based k
    D=lambda i: G(i-1)+r[i-1]*S(i)
    for i in range(1,n+1): bad+= D(i)!=G(i)+r[i-1]*S(i+1)
    for i in range(1,n):
        if (i+1)%2==1: bad+= D(i+1)-D(i)!=(r[i]-r[i-1])*S(i+1)
        else: bad+= D(i+1)/r[i]-D(i)/r[i-1]!=(1/r[i]-1/r[i-1])*G(i)
print('short chain lemma: identities fail in',bad,'cases (3000 random exact (r,T), n = 1..15)')
