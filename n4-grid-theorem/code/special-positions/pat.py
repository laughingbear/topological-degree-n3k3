# n x n pattern: diagonal = one hub a* at the end of the half-plane, every other cell its own hub (or a given labelling)
import opt,numpy as np,sys,time
def patt(n,lab_fun,cells=None):
    lab={};mem=[]
    def L(x): return lab.setdefault(x,len(lab))
    L(('a','*'))
    for r in range(n):
        for s in range(n):
            if cells and (r,s) not in cells: continue
            mem.append((L(('a',lab_fun(r,s))),L(('b',r)),L(('c',s))))
    return lab,mem
def runp(lm,seed,steps,clamp=True):
    lab,mem=lm
    # clamp by penalty-free projection: monkeypatch via mask with callable -> do own loop using opt.run in rounds
    idx=[q for (g,i),q in lab.items() if g=='a' and i!='*'];st=lab[('a','*')]
    return idx,st
def proj(X,lab):
    for (g,i),q in lab.items():
        if g=='a':
            if i=='*': X[q]=[1,0,0,0]
            else: X[q,1]=max(X[q,1],0.02*np.linalg.norm(X[q]))
def feas(lm,tries,steps=3000,kind='Aline',pr=proj,verbose=True):
    old=opt.grid;opt.grid=lambda p,m:lm;bl=1e9
    try:
        for s in range(tries):
            X,mem,lab,L,nb=opt.run(0,0,opt.MASK[kind],s,steps,proj=pr);bl=min(bl,L)
            if verbose: print('   try',s,'loss %.3g nbad %d'%(L,nb),flush=True)
            if L<1 or nb<=2:
                b,mn=opt.lpcheck(X,mem)
                if b==0: return True,X,L
        return False,None,bl
    finally: opt.grid=old
if __name__=='__main__':
    n=int(sys.argv[1]);tries=int(sys.argv[2]);mode=sys.argv[3]
    f=(lambda r,s:(r,s)) if 'all' in mode else (lambda r,s:'*' if r==s else (r,s))
    pr=proj if 'max' in mode else None
    t0=time.time();r=feas(patt(n,f),tries,int(sys.argv[4]),pr=pr);print(n,mode,'FEASIBLE' if r[0] else 'not found','loss %.3g %.0fs'%(r[2],time.time()-t0))
