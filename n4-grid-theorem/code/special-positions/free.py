import numpy as np,itertools,sys,time
import std
from scipy.optimize import linprog
def pairs(mem):
    P=[];S=[]
    for A,B in itertools.combinations(mem,2):
        P.append(list(A)+list(B));S.append([0 if x in B else -1 for x in A]+[0 if x in A else 1 for x in B])
    return np.array(P),np.array(S,float)
def check(X,mem):
    P,S=pairs(mem);bad=0
    for p,s in zip(P,S):
        A=X[p];st=s!=0;e=(~st)
        r=linprog([0]*4+[-1],A_ub=np.hstack([-(s[st,None]*A[st]),np.ones((st.sum(),1))]),b_ub=np.zeros(st.sum()),A_eq=np.hstack([A[e],np.zeros((e.sum(),1))]) if e.any() else None,b_eq=np.zeros(e.sum()) if e.any() else None,bounds=[(-1,1)]*4+[(None,1)],method='highs')
        bad+= not (r.status==0 and -r.fun>1e-8)
    return bad
def run(lm,seed,steps,pr,lr=0.02,w=3.):
    lab,mem=lm;rng=np.random.default_rng(seed);X=rng.normal(size=(len(lab),4));P,S=pairs(mem);Y=rng.normal(size=(len(P),4));st=S!=0
    m=[0*X,0*Y];v=[0*X,0*Y]
    for it in range(1,steps+1):
        if pr: pr(X,lab)
        X/=np.linalg.norm(X,axis=1,keepdims=True)
        Q=X[P];val=np.einsum('nrd,nd->nr',Q,Y);h=np.where(st,np.maximum(0,1-S*val),0);g=np.where(st,-2*h*S,2*w*val)
        if it%200==0:
            L=(h**2).sum()+w*(np.where(st,0,val)**2).sum()
            if L<1e-9: break
        gY=np.einsum('nr,nrd->nd',g,Q);gX=0*X;np.add.at(gX,P.ravel(),(g[:,:,None]*Y[:,None,:]).reshape(-1,4))
        l=lr*min(1,3*(1-it/steps)+.05)
        for a,b,mm,vv,s in ((X,gX,m[0],v[0],.3),(Y,gY,m[1],v[1],5.)):
            mm*=.9;mm+=.1*b;vv*=.99;vv+=.01*b*b;a-=l*s*(mm/(1-.9**it))/(np.sqrt(vv/(1-.99**it))+1e-12)
    if pr: pr(X,lab)
    X/=np.linalg.norm(X,axis=1,keepdims=True);return X,L
if __name__=='__main__':
    ty,p,m,tries,steps,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6])
    if ty in('around','midb','mida'):
        import pl3;pr=pl3.mk(pl3.TY[ty])
    elif ty=='stdline':
        def pr(X,lab):
            std.proj(X,lab)
            for (g,i),q in lab.items():
                if g=='a': X[q,2:]=0
    else: pr=None
    lm=std.fam(std.cellsof('grid',p,m));t0=time.time();Ls=[];ok=False
    for s in range(tries):
        X,L=run(lm,s,steps,pr);Ls.append(L)
        if L<1 and check(X,lm[1])==0: ok=True;break
        if time.time()-t0>T: break
    print('free',ty,p,m,'FEASIBLE' if ok else 'not found',len(Ls),'losses',' '.join('%.2g'%l for l in sorted(Ls)[:5]),'%.0fs'%(time.time()-t0),flush=True)
