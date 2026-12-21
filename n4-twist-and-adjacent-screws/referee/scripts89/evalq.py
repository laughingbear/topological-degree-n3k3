import sys,json
from core89 import *
def ceil_half(n): return (n+1)//2
def evaluate(G, mirror_check=True):
    V=len(G); assert V%2==0
    S=twist(G)
    x=x_(G); x2=x2_(G); xs=x_(S); x2s=x2_(S)
    sig=sigma_(G); sigs=sigma_(S)
    A,B=AB_(G); As,Bs=AB_(S)
    be=beta_(G); bes=beta_(S)
    mu=[min(a,b) for a,b in zip(A,B)]
    mp=mpar_(G); mps=mpar_(S)
    b=sum(B)/2; bs=sum(Bs)/2; aub=sum(A)/2+2*V
    R=dict(V=V,x=x,x2=x2,xs=xs,x2s=x2s,sigma=sig,sigma_s=sigs,b=b,b_s=bs,sumA=sum(A),sumB=sum(B),
           sumbeta=sum(be),summu=sum(mu),sumceil=sum(ceil_half(t) for t in be),mpar=mp,mpar_s=mps)
    C=V*V/2+V/2
    chk={}
    chk['swapAB']= (As==B and Bs==A)
    chk['beta_twist_inv']= (be==bes)
    chk['H1_beta_le_mu_le_B']= all(be[j]<=mu[j]<=B[j] for j in range(V))
    chk['P451_ub']= abs(x2-2*x)<=aub
    chk['S1_G']= (x2==sig+mp); chk['S1_S']=(x2s==sigs+mps); chk['sigma_inv']=(sig==sigs)
    chk['sharp_lambda']= abs(x2-x2s)<=R['sumceil']
    chk['H2']= 2*x<=C+x2s
    chk['H3']= abs(2*x-x2s)<=C
    chk['H3_exch']= abs(2*xs-x2)<=C
    chk['H5_identity']= (x2s==sig+mps)
    chk['H7']= b+abs(2*x-x2)<=V*V/2
    R['H2_margin']=C+x2s-2*x
    R['H3_margin']=C-abs(2*x-x2s)
    R['H3x_margin']=C-abs(2*xs-x2)
    for al in (1,0.5,0.25):
        v=x+al*x2s; R['J%g'%al]=max(v,-v); R['J%g_ratio'%al]=max(v,-v)/V/V
        vs=xs+al*x2; R['Jstar%g'%al]=max(vs,-vs)
    if mirror_check:
        M=mirror(G); Ms=twist(M)
        chk['twist_mirror_commute']= (Ms==mirror(S))
        chk['mirror_signs']= (x_(M)==-x and x2_(M)==-x2 and x2_(Ms)==-x2s)
        Am,Bm=AB_(M); chk['mirror_AB_beta']= (Am==A and Bm==B and beta_(M)==be)
    R['checks']=chk; R['allok']=all(chk.values())
    return R
if __name__=='__main__':
    import glob,os
    out={}
    for f in sorted(glob.glob('/home/claude/review89/data/*.json')):
        G=[tuple(v) for v in json.load(open(f))['G']]
        name=os.path.basename(f)[:-5]
        R=evaluate(G); out[name]=R
        print(name, {k:R[k] for k in ('V','x','x2','xs','x2s','sigma','b','sumbeta','sumceil','mpar_s','H2_margin','H3_margin','H3x_margin','J1','J0.5','J0.25')}, 'ALLOK' if R['allok'] else [k for k,v in R['checks'].items() if not v], flush=True)
    json.dump(out,open('/home/claude/review89/rev/data_results.json','w'),indent=1)
