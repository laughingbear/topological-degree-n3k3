# Local Lemma A (six points X, Y, A=P_{x-1}, A'=P_{x+1}, B=P_{y-1}, B'=P_{y+1} in R^3):
#  (i)  A on + side of Pi_y, A' on - side;  B on + side of Pi_x, B' on - side     (sides w.r.t. n_x=(A-X)x(A'-X), n_y=(B-Y)x(B'-Y))
#  (ii) the wedge W_y has points on both sides of Pi_x and W_x has points on both sides of Pi_y
#  claim: then seen along the line XY the sectors -K_x and K_y overlap properly (some generator of one is inside the other),
#         i.e. NOT( p_{y+-1} not in -K_x  and  p_{x+-1} not in -K_y ).
# control: with the sides at x reversed (wedge counts of opposite sign) the conclusion must fail sometimes.
import numpy as np
rng=np.random.default_rng(7)
def run(N,flip):
    P=rng.standard_normal((N,6,3)); X,Y,A,A2,B,B2=[P[:,i] for i in range(6)]
    nx=np.cross(A-X,A2-X); ny=np.cross(B-Y,B2-Y)
    side=lambda n,Q,R: np.einsum('ij,ij->i',n,R-Q)
    sx=-1 if flip else 1
    c1=(side(ny,Y,A)>0)&(side(ny,Y,A2)<0)&(sx*side(nx,X,B)>0)&(sx*side(nx,X,B2)<0)
    # wedge W_y = {Y - s(B-Y) - t(B2-Y)}: sides of Pi_x along its two boundary rays: sign at Y and asymptotic signs
    def straddle(n,Q,Z,U,U2):   # does the open wedge at Z (generators -(U-Z), -(U2-Z)) contain points on both sides of plane (Q,n)?
        v0=side(n,Q,Z); v1=-np.einsum('ij,ij->i',n,U-Z); v2=-np.einsum('ij,ij->i',n,U2-Z)
        pos=(v0>0)|(v1>0)|(v2>0); neg=(v0<0)|(v1<0)|(v2<0); return pos&neg
    c2=straddle(nx,X,Y,B,B2)&straddle(ny,Y,X,A,A2)
    ok=c1&c2
    # projection along XY
    e=Y-X; e/=np.linalg.norm(e,axis=1)[:,None]; t=np.cross(e,rng.standard_normal(3)); t/=np.linalg.norm(t,axis=1)[:,None]; t2=np.cross(e,t)
    pr=lambda Q: np.stack([np.einsum('ij,ij->i',Q-X,t),np.einsum('ij,ij->i',Q-X,t2)],1)
    a,a2,b,b2=pr(A),pr(A2),pr(B),pr(B2)
    det=lambda u,v:u[:,0]*v[:,1]-u[:,1]*v[:,0]
    def incone(q,u,v):  # q in open cone(u,v)
        d=det(u,v); return (det(u,q)*d>0)&(det(q,v)*d>0)
    notin=(~incone(-b,a,a2))&(~incone(-b2,a,a2))&(~incone(-a,b,b2))&(~incone(-a2,b,b2))   # condition (a)
    wind=incone(-b,a,a2)^incone(-b2,a,a2)
    return int(ok.sum()), int((ok&notin).sum()), int((ok&wind).sum())
for flip in (False,True):
    tot=np.zeros(3,int)
    for r in range(20): tot+=np.array(run(500000,flip))
    print('sides at x reversed (control)' if flip else 'Lemma A hypotheses          ', '| samples satisfying (i),(ii):',tot[0],'| of these with condition (a) [no generator inside]:',tot[1],'| with quadrilateral winding:',tot[2])
