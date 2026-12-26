# three groups in three hyperplanes through a common 2-space V={x0=x1=0}: classes of a,b,c mod V on fixed directions with fixed signs
import std,opt,numpy as np,sys,time
def mk(dirs):
    D={g:np.array(v,float)/np.linalg.norm(v) for g,v in dirs.items()}
    def pr(X,lab):
        for (g,i),q in lab.items():
            s=X[q,:2]@D[g];s=max(s,0.02*np.linalg.norm(X[q]));X[q,:2]=s*D[g]
    return pr
TY={'around':dict(a=(1,0),b=(-.5,.8),c=(-.5,-.8)),'midb':dict(a=(-1,1),b=(0,1),c=(1,1)),'mida':dict(b=(-1,1),a=(0,1),c=(1,1))}
opt.MASK['Aline']=dict(a=[1]*4,b=[1]*4,c=[1]*4)
if __name__=="__main__":
    ty,p,m,tries,steps,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6])
    t0=time.time();X,lm,L=std.search(std.cellsof('grid',p,m),tries,steps,pr=mk(TY[ty]),T=T)
    print(ty,p,m,'FEASIBLE' if X is not None else 'not found',len(L),'losses',' '.join('%.2g'%l for l in sorted(L)[:6]),'%.0fs'%(time.time()-t0),flush=True)
    if X is not None: np.save('pl3-%s-%d-%d.npy'%(ty,p,m),X)
