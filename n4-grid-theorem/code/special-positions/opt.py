import numpy as np, itertools, sys, time
from scipy.optimize import linprog
def grid(p,m):
    lab={};mem=[]
    def L(x): return lab.setdefault(x,len(lab))
    for j in range(p):
        for k in range(m): mem.append((L(('a',j-k)),L(('b',j)),L(('c',k))))
    return lab,mem
def triples(mem):
    P=[];S=[]
    for t in itertools.combinations(range(len(mem)),3):
        ps=[];ss=[]
        for (u,v) in ((0,1),(0,2),(1,2)):
            A=mem[t[u]];B=mem[t[v]]
            for x in A: ps.append(x);ss.append(0 if x in B else -1)
            for x in B: ps.append(x);ss.append(0 if x in A else 1)
        P.append(ps);S.append(ss)
    return np.array(P),np.array(S,float)
def lpcheck(X,mem,eps=1e-7,stop=True):
    P,S=triples(mem);bad=0;mn=9
    for ps,ss in zip(P,S):
        A=np.zeros((18,8))
        for r in range(18):
            q=X[ps[r]]
            if r<6:A[r,:4]=q
            elif r<12:A[r,4:]=q
            else:A[r,4:]=q;A[r,:4]=-q
        st=ss!=0
        Aub=np.hstack([-(ss[st,None]*A[st]),np.ones((st.sum(),1))])
        Aeq=np.hstack([A[~st],np.zeros(((~st).sum(),1))]) if (~st).any() else None
        r=linprog([0]*8+[-1],A_ub=Aub,b_ub=np.zeros(st.sum()),A_eq=Aeq,b_eq=np.zeros((~st).sum()) if Aeq is not None else None,bounds=[(-1,1)]*8+[(None,1)],method='highs')
        g=-r.fun if r.status==0 else -1
        mn=min(mn,g)
        if g<eps:
            bad+=1
            if stop: return bad,mn
    return bad,mn
def run(p,m,mask,seed,steps=6000,lr=0.02,T=1e9,w=3.0,X0=None,proj=None):
    rng=np.random.default_rng(seed);lab,mem=grid(p,m)
    n=len(lab);M=np.ones((n,4))
    for (g,i),q in lab.items(): M[q]=mask[g] if not callable(mask[g]) else mask[g](i)
    X=rng.normal(size=(n,4)) if X0 is None else X0.copy()
    P,S=triples(mem);N=len(P)
    Y=rng.normal(size=(N,2,4))
    G=np.zeros((18,2));G[:6,0]=1;G[6:12,1]=1;G[12:,1]=1;G[12:,0]=-1
    st=S!=0
    th=[X,Y];ms=[np.zeros_like(a) for a in th];vs=[np.zeros_like(a) for a in th]
    t0=time.time();best=None
    for it in range(1,steps+1):
        X*=M
        if proj: proj(X,lab)
        nr=np.linalg.norm(X,axis=1,keepdims=True);X/=nr
        Q=X[P]                      # N,18,4
        D=np.einsum('rs,nsd->nrd',G,Y)
        v=(Q*D).sum(2)
        h=np.where(st,np.maximum(0,1-S*v),0)
        loss_v=np.where(st,-2*h*S,2*w*v)   # dL/dv
        nb=((np.where(st,S*v<=0,abs(v)>0.05)).any(1)).sum()
        if it%200==0:
            L=(h**2).sum()+w*(np.where(st,0,v)**2).sum()
            if L<1e-9 or time.time()-t0>T: break
        gY=np.einsum('rs,nrd->nsd',G,loss_v[:,:,None]*Q)
        gX=np.zeros_like(X);np.add.at(gX,P.ravel(),(loss_v[:,:,None]*D).reshape(-1,4));gX*=M
        l=lr*min(1,3*(1-it/steps)+0.05)
        for a,g,mm,vv,s in ((X,gX,ms[0],vs[0],0.3),(Y,gY,ms[1],vs[1],5.0)):
            mm*=0.9;mm+=0.1*g;vv*=0.99;vv+=0.01*g*g
            a-=l*s*(mm/(1-0.9**it))/(np.sqrt(vv/(1-0.99**it))+1e-12)
    X*=M
    if proj: proj(X,lab)
    X/=np.linalg.norm(X,axis=1,keepdims=True)
    return X,mem,lab,L,nb
MASK={'gen':dict(a=[1]*4,b=[1]*4,c=[1]*4),
 'Aline':dict(a=[1,1,0,0],b=[1]*4,c=[1]*4),
 'AlineBCpl':dict(a=[1,1,0,0],b=[0,1,1,1],c=[1,0,1,1]),
 'Bline':dict(a=[1]*4,b=[1,1,0,0],c=[1]*4),
 'Apl':dict(a=[1,1,1,0],b=[1]*4,c=[1]*4),
 'Bpl':dict(a=[1]*4,b=[1,1,1,0],c=[1]*4),
 '3pl':dict(a=[1,1,1,0],b=[1,1,0,1],c=[1,0,1,1]),   # three hyperplanes through common 1-ray e1
}
if __name__=='__main__':
    p,m=int(sys.argv[1]),int(sys.argv[2]);kind=sys.argv[3];n=int(sys.argv[4]);steps=int(sys.argv[5]);T=float(sys.argv[6])
    t0=time.time();s=0
    while s<n and time.time()-t0<T:
        X,mem,lab,L,nb=run(p,m,MASK[kind],s,steps)
        ok=''
        if L<0.5 or nb<=2:
            b,mn=lpcheck(X,mem);ok='LP bad=%d min=%.2g'%(b,mn)
            if b==0: np.save('found-%s-%dx%d-%d.npy'%(kind,p,m,s),X)
        print(p,m,kind,s,'loss %.3g nbad %d'%(L,nb),ok,'%.0fs'%(time.time()-t0),flush=True);s+=1
        if 'bad=0' in ok and '-all' not in sys.argv: break
