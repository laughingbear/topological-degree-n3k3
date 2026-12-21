import sys,itertools,random,json; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *
import numpy as np
P12=[(-88,-1990,1746,-3466),(3459,1911,-829,166),(-2644,2155,-3996,1035),(-2827,-2363,3321,1218),(3786,-2078,2712,-858),(223,3035,-3733,-3463),(-2384,819,2437,2163),(3193,-3786,-221,3633),(-104,-2074,-2286,-2683),(785,2159,1963,-3452),(2124,3610,216,3935),(-2415,-2746,-1732,1675)]
g=list(map(int,open('runs/x_alpha2_14.txt').read().split('\n')[1].split()[1:]))
P14=twist([tuple(g[4*i:4*i+4]) for i in range(14)])
def I_chain(K,tris):
    n=len(K); return sum(cf*arc_tri(K[i],K[(i+1)%n],*t) for i in range(n) for cf,t in tris)
def a_opt(G):
    """a = 1/2 sum_j #(G1 cap P_j), minimised over perturbations: the signs of D_k at the 3 in-plane vertices p_{k-1},p_k,p_{k+1}
       are free and independent (D_{j-1},D_j,D_{j+1} independent functionals at p_j), so minimise per sphere."""
    V=len(G); tot=0; per=[]
    for j in range(1,V+1):
        s=[sg(Dj(G,j,p(G,i))) for i in range(1,V+1)]
        free=[(j-2)%V,(j-1)%V,j%V]   # 0-based positions of p_{j-1},p_j,p_{j+1}
        best=10**9
        for ch in itertools.product((1,-1),repeat=3):
            t=s[:]
            for pos,c in zip(free,ch): t[pos]=c
            assert 0 not in t
            best=min(best,sum(1 for i in range(V) if t[i]!=t[(i+1)%V]))
        per.append(best); tot+=best
    return tot/2,per
def full(G):
    V=len(G); H,Q=halves(G); R={}
    R['V']=V; R['x']=x_(G); R['x2']=x2_(G)
    R['xH']=x_(H); R['xQ']=x_(Q); R['sigma']=R['xH']+R['xQ']; R['lk(H,-Q)']=lk(H,anti(Q))
    A,B=AB_(G); be=beta_(G); mu=[min(u,v) for u,v in zip(A,B)]
    R['A']=A;R['B']=B;R['mu']=mu;R['beta']=be
    R['b']=sum(B)/2; R['half_sum_mu']=sum(mu)/2; R['half_sum_beta']=sum(be)/2; R['sum_ceil_beta']=sum((t+1)//2 for t in be)
    R['a_opt'],R['a_per_sphere']=a_opt(G); R['a_ub']=sum(A)/2+2*V
    mpar=0; mx=0
    for j in range(1,V+1):
        tri=[(1,(neg(p(G,j-1)),neg(p(G,j)),neg(p(G,j+1))))]
        if j%2: mpar+=I_chain(H,tri); mx+=I_chain(Q,tri)
        else: mpar+=I_chain(Q,tri); mx+=I_chain(H,tri)
    R['mpar']=mpar; R['mcross']=mx
    R['S1_ok']=(R['x2']==R['sigma']+mpar); R['S2_ok']=(R['x2']==2*R['lk(H,-Q)']+mx)
    lam=[]
    for j in range(1,V+1):
        K=H if j%2 else Q
        L=[(1,(p(G,j-1),p(G,j),p(G,j+1))),(-1,(p(G,j-1),neg(p(G,j)),p(G,j+1)))]
        lam.append(I_chain(anti(K),L))
    R['lambda_j']=lam
    return R
def shape(G):
    M=np.array(G,float); M/=np.linalg.norm(M,axis=1)[:,None]
    sv=lambda X: np.round(np.linalg.svd(X,compute_uv=False),3).tolist()
    V=len(G); H=M[1::2]; Q=M[0::2]
    # nearest other vertex (angle), to detect cable/2-strand structure
    ang=np.degrees(np.arccos(np.clip(M@M.T,-1,1))); np.fill_diagonal(ang,999)
    edge=[round(float(ang[i,(i+1)%V]),1) for i in range(V)]
    near=[(int(np.argmin(ang[i])),round(float(ang[i].min()),1)) for i in range(V)]
    # antipodal near-coincidences
    anti_ang=np.degrees(np.arccos(np.clip(-M@M.T,-1,1))); np.fill_diagonal(anti_ang,999)
    return dict(sv_all=sv(M),sv_H=sv(H),sv_Q=sv(Q),edge_angles=edge,nearest=near,min_antipodal_angle=round(float(anti_ang.min()),1))
out={}
for name,G in (('P12',P12),('P14',P14)):
    for tag,X in (('G',G),('G*',twist(G))):
        R=full(X); R.update(shape(X)); out[name+' '+tag]=R
        print(name,tag,json.dumps(R),flush=True)
json.dump(out,open('ptable.json','w'),indent=1)
