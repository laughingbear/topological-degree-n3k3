import numpy as np
from full import row_ok
import full; full.T=25
from lp import mpow
rng=np.random.default_rng(9)
def run(name,mkG,Ebasis,extra_row=None,trials=80):
    mx=0;hist={}
    for _ in range(trials):
        G=mkG()
        ang=np.linspace(0,2*np.pi,6,endpoint=False)+rng.uniform(0,1)
        e0,e1,e2=Ebasis
        rows=[e0+.6*np.cos(a)*e1+.6*np.sin(a)*e2 for a in ang]
        if extra_row is not None: rows.append(extra_row)
        J=list(range(-2,-2+len(rows))); B=dict(zip(J,rows))
        c=rng.normal(size=5); j0=int(rng.integers(-2,4))
        h=mpow(G,j0)@c+rng.normal(scale=.3,size=5)
        g=[j for j in J if row_ok(G,c,h,B,j,j)]
        hist[len(g)]=hist.get(len(g),0)+1; mx=max(mx,len(g))
        if extra_row is not None and J[-1] in g: print("  ROW ON mu FEASIBLE?!")
    print(f"{name}: max feasible rows {mx}, hist {dict(sorted(hist.items()))}")
E=np.eye(5)
# (3,1,1) nu=1: G = I+N, N e0=e1, N e1=e2 ; eigenspace span{e2,e3,e4}
def G311():
    N=np.zeros((5,5)); N[1,0]=1; N[2,1]=1; return np.eye(5)+N
run("(3,1,1)",G311,(E[3]+E[4]+E[2]*0.3,E[2],E[3]-E[4]))
# (2,1,1)+mu: N e0=e1 ; eigenspace span{e1,e2,e3}; mu on e4
def G211():
    N=np.zeros((5,5)); N[1,0]=1; G=np.eye(5)+N; G[4,4]=rng.choice([rng.uniform(.3,.9),rng.uniform(1.1,3)]); return G
run("(2,1,1)+mu",G211,(E[1]*.3+E[2]+E[3],E[2]-E[3],E[1]),extra_row=E[4])
# (2,2,1): N e0=e1, N e2=e3 ; eigenspace span{e1,e3,e4}
def G221():
    N=np.zeros((5,5)); N[1,0]=1; N[3,2]=1; return np.eye(5)+N
run("(2,2,1)",G221,(E[1]*.3+E[3]*.3+E[4],E[1],E[3]))
