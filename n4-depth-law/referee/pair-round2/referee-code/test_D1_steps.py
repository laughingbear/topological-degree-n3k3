# D1 sections 2-3, step by step, in my own coordinates.  M = origin.
import numpy as np, collections
from fractions import Fraction as Fr
from scipy.optimize import linprog
rng=np.random.default_rng(31415); R=collections.Counter()
def inW(Z,U1,U2):
    s,t=rng.exponential(1,2)*10**rng.uniform(-1,1,2); return Z-s*(U1-Z)-t*(U2-Z)
def crossesW(p,q,Z,U1,U2):
    a,a2=U1-Z,U2-Z
    try: tau,s,t=np.linalg.solve(np.array([q-p,a,a2]).T,Z-p)
    except np.linalg.LinAlgError: return 0,None
    if 0<tau<1 and s>0 and t>0:
        n=np.cross(a,a2); return (1 if n@(p-Z)<0 else -1), p+tau*(q-p)
    return 0,None
def foot(p,q,nrm):                       # point of the line pq on the plane {nrm.P=0}
    t=(nrm@p)/(nrm@(p-q)); return p+t*(q-p)

def chain(b,samesign=True,maxtry=60):
    """build A=Q_1,...,Q_{2b} with: odd edges 1..2b-1 cross W_y positively, even edges 2..2b-2 cross W_x positively
       (negatively if not samesign), all sides as in section 1.  The last edge (Q_2b,B) is NOT imposed."""
    X,Y,A,B=rng.standard_normal((4,3))*10**rng.uniform(-.5,.5,(4,1)); M=np.zeros(3)
    nx=np.cross(M-X,A-X); ny=np.cross(B-Y,M-Y); sx=1 if samesign else -1
    if not (ny@(A-Y)<0 and sx*(nx@(B-X))>0): return None
    Q=[A]
    for i in range(1,2*b):
        for tr in range(maxtry):
            if i%2: c=inW(Y,B,M); q=Q[-1]+(1+rng.exponential(1)*10**rng.uniform(-1,1))*(c-Q[-1]); ok= sx*(nx@(q-X))<0      # Q_{i+1}, i+1 even: negative side of Pi_x
            else:   c=inW(X,M,A); q=Q[-1]+(1+rng.exponential(1)*10**rng.uniform(-1,1))*(c-Q[-1]); ok= ny@(q-Y)<0          # Q_{i+1} odd: negative side of Pi_y
            if ok: break
        else: return None
        Q.append(q)
    return X,Y,A,B,nx,ny,Q

FAILED=[]
EQKEYS=['(S2) phi_1','(S3) perspectivity fails','sec.3: h(phi','sec.3: h(psi','REFEREE: h u_n']
def analyse(b,cfg,tag):
    before=sum(v for k,v in R.items() if any(e in k for e in EQKEYS))
    _analyse(b,cfg,tag)
    if sum(v for k,v in R.items() if any(e in k for e in EQKEYS))>before: FAILED.append((b,cfg))
def _analyse(b,cfg,tag):
    X,Y,A,B,nx,ny,Q=cfg; M=np.zeros(3); Q=Q+[B]; n=2*b-1
    g=rng.standard_normal(3); Rows=np.array([g,-ny,nx]); h=np.sign(np.linalg.det(Rows)); co=lambda P:Rows@P   # (e;alpha,beta); h = handedness of the dual basis
    cA,cB,cX,cY=co(A),co(B),co(X),co(Y)
    R[tag+'chains']+=1
    R[tag+'coords: A=(.,a>0,0), B=(.,0,beta_B>0) violated']+= not(cA[1]>0 and abs(cA[2])<1e-9*np.abs(cA).max() and cB[2]>0 and abs(cB[1])<1e-9*np.abs(cB).max())
    phiA,phiX,psiB,psiY=cA[0]/cA[1],cX[0]/cX[1],cB[0]/cB[2],cY[0]/cY[2]
    # (S1) both determinant expansions, numerically, and the two sign statements
    lhs1=nx@(B-X); rhs1=h*cB[2]*cA[1]*cX[1]*(phiA-phiX); lhs2=ny@(A-Y); rhs2=h*cA[1]*cY[2]*cB[2]*(psiB-psiY)
    R[tag+'(S1) n_x.(B-X) not a positive multiple of h b_B a a_X (phi_A-phi_X)']+= not(lhs1*rhs1>0)
    R[tag+'(S1) n_y.(A-Y) not a positive multiple of h a b_Y b_B (psi_B-psi_Y)']+= not(lhs2*rhs2>0)
    R[tag+'(S1) ratio lhs/rhs differs between the two expansions']+= abs(lhs1/rhs1-lhs2/rhs2)>1e-6*abs(lhs1/rhs1)
    R[tag+'sign case (sgn alpha_X, sgn beta_Y) = (%+d,%+d)'%(np.sign(cX[1]),np.sign(cY[2]))]+=1
    nc = crossesW(X,A,Y,B,M)[0]==0 and crossesW(2*Y-X,A,Y,B,M)[0]==0 and crossesW(B,Y,X,M,A)[0]==0 and crossesW(B,2*X-Y,X,M,A)[0]==0
    if nc: R[tag+'with the four non-crossings of slots (X,A),(B,Y) also imposed: sign case (%+d,%+d)'%(np.sign(cX[1]),np.sign(cY[2]))]+=1
    cq=[co(q) for q in Q]                                   # cq[i-1] = Q_i
    # quadrants
    R[tag+'quadrants of Q_2..Q_2b wrong']+= not all((cq[i-1][1]>0 and cq[i-1][2]>0) if i%2 else (cq[i-1][1]<0 and cq[i-1][2]<0) for i in range(2,2*b+1))
    phi=[None]; psi=[None]; r=[None]
    for i in range(1,2*b+1):
        p,q=Q[i-1],Q[i]; fx=co(foot(p,q,nx)); fy=co(foot(p,q,ny)); phi.append(fx[0]/fx[1]); psi.append(fy[0]/fy[2])
        if i<=n: r.append(cq[i][2]/cq[i][1])
        up = None
        if 2<=i<=n: up = r[i]>r[i-1]
        if i%2:   # odd edge: foot on Pi_y lies in W_y by construction
            typ='a' if fy[2]<0 else "b'"; sg=int(np.sign(h*(psi[i]-psiB)))
            R[tag+'(S5) odd edge: type %s but h(psi_c-psi_B) has the wrong sign'%typ]+= sg!=(-1 if typ=='a' else 1)
            if up is not None: R[tag+'(S4) odd edge: type %s but slope goes the wrong way'%typ]+= up!=(typ=='a')
            if i==1: R[tag+'(S4) edge 1 not of type a']+= typ!='a'
            R[tag+'odd edges of type '+typ]+=1
        else:
            typ='b' if fx[1]<0 else "a'"
            if i<2*b:
                sg=int(np.sign(h*(phi[i]-phiA)))
                R[tag+'(S5) even edge: type %s but h(phi_d-phi_A) has the wrong sign'%typ]+= sg!=(1 if typ=='b' else -1)
                R[tag+'(S4) even edge: type %s but slope goes the wrong way'%typ]+= up!=(typ=='b')
                R[tag+'even edges of type '+typ]+=1
            else: R[tag+'(S4) edge 2b not of type b']+= typ!='b'
    R[tag+'(S2) phi_1 != phi_A or psi_2b != psi_B']+= abs(phi[1]-phiA)>1e-6*(1+abs(phiA)+abs(phi[1])) or abs(psi[2*b]-psiB)>1e-6*(1+abs(psiB)+abs(psi[2*b]))
    for i in range(1,n+1):
        R[tag+'(S3) perspectivity fails']+= abs((phi[i+1]-phi[i])+r[i]*(psi[i+1]-psi[i]))>1e-6*(abs(phi[i+1])+abs(phi[i])+r[i]*(abs(psi[i+1])+abs(psi[i])))
        R[tag+'(S3) r_i <= 0']+= r[i]<=0
    T=[None]+[h*(psi[i+1]-psi[i]) for i in range(1,n+1)]
    G=lambda k: sum(r[i]*T[i] for i in range(1,k+1)); S=lambda k: sum(T[i] for i in range(k,n+1))
    for j in range(1,b+1): R[tag+'sec.3: h(phi_2j-phi_A) != -G_{2j-1}']+= abs(h*(phi[2*j]-phiA)+G(2*j-1))>1e-6*(1+sum(abs(r[i]*T[i]) for i in range(1,2*j))+abs(phi[2*j])+abs(phiA))
    for j in range(0,b): R[tag+'sec.3: h(psi_2j+1-psi_B) != -S_{2j+1}']+= abs(h*(psi[2*j+1]-psiB)+S(2*j+1))>1e-6*(1+sum(abs(T[i]) for i in range(2*j+1,n+1))+abs(psi[2*j+1])+abs(psiB))
    # my invariant: u_i := e/alpha - phi_A - (beta/alpha) psi_B at Q_{i+1}; claim h u_i < 0 for i=1..n
    u=[h*(cq[i][0]/cq[i][1]-phiA-r[i]*psiB) for i in range(1,n+1)]
    R[tag+'REFEREE invariant h*u_i<0 violated (i=1..2b-1)']+= not all(t<0 for t in u)
    R[tag+'REFEREE: h u_n != h(phi_2b - phi_A)']+= abs(u[-1]-h*(phi[2*b]-phiA))>1e-6*(1+abs(cq[n][0]/cq[n][1])+abs(phiA)+abs(r[n]*psiB)+abs(phi[2*b]))
    # what the chain lemma predicts for the last edge: G_n>0, i.e. its foot is on the wrong side, so it cannot be in W_x
    last,_=crossesW(Q[2*b-1],B,X,M,A)
    R[tag+'chain lemma prediction G_n>0 violated']+= not G(n)>0
    R[tag+'LAST EDGE crosses W_x with the required sign (= the excluded configuration)']+= last==(1 if tag.startswith('same') else -1)

for b in (1,2,3,4,5):
    got=0; tries=0
    while got<(4000 if b<5 else 1500) and tries<3_000_000:
        tries+=1; cfg=chain(b)
        if cfg is None: continue
        got+=1; analyse(b,cfg,'same sign  V=%2d: '%(2*b+4))
    R['same sign  V=%2d: constructed/tries = %d/%d'%(2*b+4,got,tries)]=1
# control: opposite sign at x (even edges cross W_x negatively, B on the negative side of Pi_x): the last edge CAN cross
def analyse_ctl(b,cfg):
    X,Y,A,B,nx,ny,Q=cfg; last,_=crossesW(Q[2*b-1],B,X,np.zeros(3),A)
    R['opposite-sign control V=%2d: chains'%(2*b+4)]+=1; R['opposite-sign control V=%2d: last edge crosses W_x negatively (configuration EXISTS)'%(2*b+4)]+= last==-1
for b in (1,2,3,4):
    got=0; tries=0
    while got<4000 and tries<3_000_000:
        tries+=1; cfg=chain(b,samesign=False)
        if cfg is None: continue
        got+=1; analyse_ctl(b,cfg)
for k,v in sorted(R.items()): print('%7d  %s'%(v,k))
# exact recheck (Fractions) of the equalities on the chains where a floating-point equality test failed
def exact(b,cfg):
    X,Y,A,B,nx,ny,Q=cfg; F=lambda v:[Fr(float(t)) for t in v]; X,Y,A,B=map(F,(X,Y,A,B)); Q=[F(q) for q in Q]+[B]; n=2*b-1
    cr=lambda a,c:[a[1]*c[2]-a[2]*c[1],a[2]*c[0]-a[0]*c[2],a[0]*c[1]-a[1]*c[0]]; dot=lambda a,c:sum(p*q for p,q in zip(a,c)); sub=lambda a,c:[p-q for p,q in zip(a,c)]
    nx=cr([-t for t in X],sub(A,X)); ny=cr(sub(B,Y),[-t for t in Y]); g=[Fr(3),Fr(-7),Fr(5)]
    co=lambda P:(dot(g,P),-dot(ny,P),dot(nx,P)); cA,cB=co(A),co(B); phiA=cA[0]/cA[1]; psiB=cB[0]/cB[2]
    def foot(p,q,nrm): t=dot(nrm,p)/dot(nrm,sub(p,q)); return [a+t*(c-a) for a,c in zip(p,q)]
    phi=[None];psi=[None];r=[None]; cq=[co(q) for q in Q]
    for i in range(1,2*b+1):
        fx=co(foot(Q[i-1],Q[i],nx)); fy=co(foot(Q[i-1],Q[i],ny)); phi.append(fx[0]/fx[1]); psi.append(fy[0]/fy[2])
        if i<=n: r.append(cq[i][2]/cq[i][1])
    bad=(phi[1]!=phiA)+(psi[2*b]!=psiB)+sum((phi[i+1]-phi[i])+r[i]*(psi[i+1]-psi[i])!=0 for i in range(1,n+1))
    bad+= (cq[n][0]/cq[n][1]-phiA-r[n]*psiB)!=(phi[2*b]-phiA)
    inv=[(cq[i][0]/cq[i][1]-phiA-r[i]*psiB) for i in range(1,n+1)]
    return bad, all(t<0 for t in inv) or all(t>0 for t in inv), max(abs(float(t)) for q in Q for t in q)
print('\nchains with a failed floating-point equality test: %d; exact recheck of the same equalities:'%len(FAILED))
for b,cfg in FAILED:
    bad,const,mx=exact(b,cfg); print('   V=%d: exact failures %d; invariant of constant sign (exact): %s; largest coordinate %.3g'%(2*b+4,bad,const,mx))

# ---- the chain lemma as pure linear algebra
print('\n-- chain lemma: exact identity and signs of the multipliers (Fractions)')
bad=0; badsign=0; tot=0
for trial in range(3000):
    b=int(rng.integers(1,8)); n=2*b-1
    r=[None]+[Fr(int(rng.integers(1,60)),int(rng.integers(1,60))) for _ in range(n)]
    if trial%5==0 and n>=3: j=int(rng.integers(1,b)); r[2*j]=r[2*j-1]            # equal slopes r_2j = r_{2j-1}
    T=[None]+[Fr(int(rng.integers(-50,51)),int(rng.integers(1,20))) for _ in range(n)]
    Mm=[None,Fr(1)]
    for i in range(2,n+1): Mm.append(Mm[i-1]*r[i-1]/r[i] if i%2==0 else Mm[i-1])
    Mm.append(Fr(0)); N=[Fr(0)]+[r[i]*Mm[i] for i in range(1,n+1)]
    G=lambda k: sum(r[i]*T[i] for i in range(1,k+1)); S=lambda k: sum(T[i] for i in range(k,n+1))
    tot+=1; bad+= sum((Mm[k]-Mm[k+1])*G(k) for k in range(1,n+1,2))-sum((N[k]-N[k-1])*S(k) for k in range(1,n+1,2))!=0
    for j in range(1,b):
        badsign+= ((Mm[2*j-1]-Mm[2*j]>0)!=(r[2*j]>r[2*j-1])) or ((N[2*j+1]-N[2*j]>0)!=(r[2*j+1]>r[2*j]))
        badsign+= N[2*j]!=N[2*j-1]
    badsign+= not(Mm[n]>0 and N[1]>0)
print('identity fails: %d of %d;  sign/telescoping claims about mu, nu fail: %d'%(bad,tot,badsign))

print('\n-- chain lemma as an LP: for random slopes r, is there T with all the required signs of G_{2j-1}, S_{2j+1}?')
def system(r,b):
    n=2*b-1; rows=[]
    for j in range(1,b+1):
        typb = True if j==b else r[2*j]>r[2*j-1]
        row=np.zeros(n); row[:2*j-1]=r[1:2*j]; rows.append(row if typb else -row)          # need row.T < 0  (G<0 if type b, G>0 if a')
    for j in range(0,b):
        typa = True if j==0 else r[2*j+1]>r[2*j]
        row=np.zeros(n); row[2*j:]=1; rows.append(-row if typa else row)                    # S>0 if type a, S<0 if b'
    return np.array(rows)
feas=0; tot=0; dropfeas=collections.Counter(); droptot=0
for trial in range(4000):
    b=int(rng.integers(1,13)); n=2*b-1; r=np.concatenate([[0],rng.exponential(1,n)+0.02]); A=system(r,b)
    res=linprog(np.zeros(n),A_ub=A,b_ub=-np.ones(len(A)),bounds=[(None,None)]*n,method='highs'); tot+=1; feas+= res.status==0
    if trial<800:
        for k in range(len(A)):
            A2=np.delete(A,k,0); res=linprog(np.zeros(n),A_ub=A2,b_ub=-np.ones(len(A2)),bounds=[(None,None)]*n,method='highs') if len(A2) else None
            droptot+=1; dropfeas['feasible after dropping one inequality']+= (res is None) or res.status==0
print('feasible systems: %d of %d  (the lemma says 0)'%(feas,tot))
print('after dropping any single inequality: feasible in %d of %d cases'%(dropfeas['feasible after dropping one inequality'],droptot))
