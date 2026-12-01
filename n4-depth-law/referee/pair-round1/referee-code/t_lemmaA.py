# C6 (Lemma A): six points X,Y,A=P_{x-1},A2=P_{x+1},B=P_{y-1},B2=P_{y+1}; hypotheses coded from RECORD 4.2-4.3 in 3-D form
# (no projected formulas), three sampling distributions.  Then the 8-point version: is (ii) really forced by 4.2?
import numpy as np
rng=np.random.default_rng(2026)
dot=lambda a,b: np.einsum('ij,ij->i',a,b)
def sample(N,kind):
    P=rng.standard_normal((N,8,3))
    if kind==1: P*=np.exp(rng.standard_normal((N,8,1)))            # very different scales
    if kind==2: P=P*np.array([1,1,0.05])+rng.standard_normal((N,1,3))  # nearly planar
    if kind==3: P[:,1]=P[:,0]+0.1*P[:,1]                           # X and Y close together
    return P
def hyp(X,Y,A,A2,B,B2,flipx=False):
    nx=np.cross(A-X,A2-X); ny=np.cross(B-Y,B2-Y); sx=-1 if flipx else 1
    i =(dot(ny,A-Y)>0)&(dot(ny,A2-Y)<0)                 # (i)
    ip=(sx*dot(nx,B-X)>0)&(sx*dot(nx,B2-X)<0)           # (i')
    # (ii): lambda* = Pi_x ∩ Pi_y meets W_y={Y-s(B-Y)-t(B2-Y)}: n_x.(Y-X) - s n_x.(B-Y) - t n_x.(B2-Y) = 0 for some s,t>0
    def meets(n,Q,Z,U,U2):
        c0=dot(n,Z-Q); a=dot(n,U-Z); b=dot(n,U2-Z)
        return ((c0>0)&((a>0)|(b>0)))|((c0<0)&((a<0)|(b<0)))
    ii=meets(nx,X,Y,B,B2); iip=meets(ny,Y,X,A,A2)
    # (a): p_{x±1} not in -K_y, p_{y±1} not in -K_x  (projection along e=Y-X; K_y=cone(p_{y-1},p_{y+1}))
    e=Y-X
    def inneg(Pk,base,U,U2,ctr):   # (Pk-base) ≡ -(al (U-ctr) + be (U2-ctr))  mod e, al,be>0
        M=np.stack([-(U-ctr),-(U2-ctr),e],2); co=np.linalg.solve(M,(Pk-base)[...,None])[...,0]
        return (co[:,0]>0)&(co[:,1]>0)
    gen_in=inneg(A,X,B,B2,Y)|inneg(A2,X,B,B2,Y)|inneg(B,Y,A,A2,X)|inneg(B2,Y,A,A2,X)
    return i&ip&ii&iip, ~gen_in, i&ip
tot={}
for kind in range(4):
    for flip in (False,True):
        h=a=n=0; h0=0
        for r in range(12):
            P=sample(400000,kind); X,Y,A,A2,B,B2=[P[:,k] for k in range(6)]
            H,Aa,I=hyp(X,Y,A,A2,B,B2,flip); h+=int(H.sum()); a+=int((H&Aa).sum()); n+=len(H); h0+=int((I&Aa).sum())
        print(f"distribution {kind} {'CONTROL (sides at x reversed)' if flip else 'Lemma A                      '}: samples {n}, (i),(i'),(ii),(ii') hold: {h}, of these (a) holds: {a}"
              f"   [with (i),(i') only, (a) holds in {h0}: so (ii),(ii') are needed]")
# 8-point version of 4.2: A0=P_{x-2}, A3=P_{x+2}.  Hypotheses exactly as derived there:
#   edges (A0,A) and (A2,A3) cross W_y from n_y<0 to n_y>0 ; A3 on the negative, A0 on the positive side of Pi_x.
#   Claim of 4.2: then (ii) holds (lambda* meets W_y).
def crossW(P0,P1,Y,B,B2):
    b=B-Y; b2=B2-Y; n_=np.cross(b,b2); h0=dot(n_,P0-Y); h1=dot(n_,P1-Y); lam=h0/(h0-h1); q=P0+lam[:,None]*(P1-P0)-Y
    co=np.linalg.solve(np.stack([-b,-b2,n_],2),q[...,None])[...,0]
    return (h0<0)&(h1>0)&(co[:,0]>0)&(co[:,1]>0)
n=h=ok=0
for r in range(40):
    P=sample(400000,r%3); X,Y,A,A2,B,B2,A0,A3=[P[:,k] for k in range(8)]
    nx=np.cross(A-X,A2-X)
    H=crossW(A0,A,Y,B,B2)&crossW(A2,A3,Y,B,B2)&(dot(nx,A3-X)<0)&(dot(nx,A0-X)>0)
    c0=dot(nx,Y-X); a_=dot(nx,B-Y); b_=dot(nx,B2-Y); ii=((c0>0)&((a_>0)|(b_>0)))|((c0<0)&((a_<0)|(b_<0)))
    n+=len(H); h+=int(H.sum()); ok+=int((H&ii).sum())
print(f"4.2, eight points: samples {n}; both edges cross W_y positively and P_(x±2) on the stated sides of Pi_x: {h}; of these (ii) holds: {ok}")
