# standard position for A on a line: A = (cos,sin,0,0) in the open right half plane, b base x<0, c base x>0, base weight >0
import opt,pat,numpy as np,sys,time
def proj(X,lab,extra=None):
    nr=np.linalg.norm(X,axis=1);d=0.01*nr
    for (g,i),q in lab.items():
        if g=='a': 
            X[q,0]=max(X[q,0],d[q])
        else:
            X[q,3]=max(X[q,3],d[q])
            X[q,2]=min(X[q,2],-d[q]) if g=='b' else max(X[q,2],d[q])
def cellsof(kind,n,m):
    if kind=='grid': return [(('a',r-s),('b',r),('c',s)) for r in range(n) for s in range(m)]
    if kind=='hub': return [(('a','*' if r==s else (r,s)),('b',r),('c',s)) for r in range(n) for s in range(m)]
    if kind=='all': return [(('a',(r,s)),('b',r),('c',s)) for r in range(n) for s in range(m)]
def fam(tr):
    lab={};mem=[]
    for t in tr: mem.append(tuple(lab.setdefault(x,len(lab)) for x in t))
    return lab,mem
def search(tr,tries,steps,pr=proj,T=1e9,verbose=False,lr=0.02):
    lm=fam(tr);old=opt.grid;opt.grid=lambda p,m:lm;bl=1e9;t0=time.time();Ls=[]
    try:
        for s in range(tries):
            X,mem,lab,L,nb=opt.run(0,0,opt.MASK['Aline'],s,steps,proj=pr,lr=lr);Ls.append(L)
            if L<1 or nb<=2:
                b,mn=opt.lpcheck(X,mem)
                if b==0: return X,lm,Ls
            if time.time()-t0>T: break
        return None,lm,Ls
    finally: opt.grid=old
if __name__=='__main__':
    k,n,m,tries,steps,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6])
    t0=time.time();X,lm,Ls=search(cellsof(k,n,m),tries,steps,T=T)
    print(k,n,m,'FEASIBLE' if X is not None else 'not found','tries',len(Ls),'losses',' '.join('%.2g'%l for l in sorted(Ls)[:8]),'%.0fs'%(time.time()-t0),flush=True)
    if X is not None: np.save('std-%s-%d-%d.npy'%(k,n,m),X)
