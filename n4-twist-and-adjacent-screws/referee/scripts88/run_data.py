import sys,json,glob,random,os; sys.path.insert(0,'/home/claude/review88/rev')
from core import *; from q88 import *
rows=[]
def group(f):
    n=os.path.basename(f)
    return 'screw' if n.startswith('screw') else ('F(large-x)' if n.startswith('F') else 'sigma-large')
for f in sorted(glob.glob('/home/claude/review88/data/*.json')):
    G=[tuple(p) for p in json.load(open(f))['G']]; V=len(G); S=flip_odd(G); H,Q=halves(G); Hs,Qs=halves(S)
    r=lambda: random.Random(99)
    # genericity
    minors_ok = all(det4([G[i] for i in c])!=0 for c in itertools.combinations(range(V),4))
    x=xx(G,r()); xs=xx(S,r()); X2=x2(G,r()); X2s=x2(S,r())
    sig=xx(H,r())+xx(Q,r()); sigs=xx(Hs,r())+xx(Qs,r())
    A,B,_=AB(G); As,Bs,_=AB(S); be=betas(G); bes=betas(S)
    mp=mpar(G); mps=mpar(S); lt=lam_terms(G); lam=sum(lt)
    b2=sum(B); mu=[min(p,q) for p,q in zip(A,B)]
    # halves of Gamma*: Hs == H, Qs == A Q ?
    halves_ok = (Hs==H and Qs==A_(Q))
    # direct lune count + alternation
    dir_ok=True; alt_ok=True; perj_ok=True
    for j in range(1,V+1):
        tot,ev,nz=lune_direct(G,j)
        if tot!=lt[j-1]: dir_ok=False
        if len(ev)!=be[j-1]: alt_ok=False   # strict crossings of AK_j == beta_j
        for k in range(len(ev)-1):
            pass
        if 2*abs(lt[j-1])>be[j-1]+1: perj_ok=False
    # E and G4
    E_s=sum(As)//1/2+2*xs-X2s  # use exact halves
    twoE_s=sum(As)+4*xs-2*X2s
    g4 = (2*X2-b2)==(4*xs+2*lam-twoE_s)
    e_bounds = (-4*V<=twoE_s<=2*sum(As)+4*V)
    rec=dict(name=os.path.basename(f)[:-5],grp=group(f),V=V,x=x,x2=X2,b=b2/2,x_s=xs,x2_s=X2s,sig=sig,sig_s=sigs,
        mpar=mp,mpar_s=mps,lam=lam,halfsumbeta=sum(be)/2,halfsummu=sum(mu)/2,
        swap=(As==B and Bs==A), mu_same=([min(p,q) for p,q in zip(As,Bs)]==mu), beta_same=(bes==be),
        minors_ok=minors_ok, halves_ok=halves_ok,
        lune_identity=(X2==X2s+lam), lam_eq_mpar=(lam==mp-mps), S1=(X2==sig+mp and X2s==sigs+mps),
        lam_bound=(2*abs(lam)<=sum(be)+V), perj=perj_ok, direct=dir_ok, nstrict_eq_beta=alt_ok,
        G4=g4, Ebounds=e_bounds, twoE_s=twoE_s,
        G5=(2*X2<=2*max(X2s,0)+sum(be)+V), G5b=(2*X2<=2*max(X2s,0)+b2+V),
        G5sym=(2*X2s<=2*max(X2,0)+sum(be)+V),
        T=(2*X2<=b2+V), Zs=X2-b2/2-V/2,
        old_bound=sig+sum(mu)/2+V/2, new_bound=X2s+sum(be)/2+V/2)
    rows.append(rec); print(json.dumps(rec),flush=True)
json.dump(rows,open('/home/claude/review88/rev/data_results.json','w'),indent=0)
