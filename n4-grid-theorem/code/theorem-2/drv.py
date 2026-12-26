import sys,time,pickle,random,subprocess,os
import numpy as np
from cegar import *
FULL=os.environ.get('FULL','0')
SHAPES=['closed','path','star','one','disj']
def drive(name,pts,mem,r,xs,ys,hom,shapes,budget,lib,seed=1,maxnew=4,per=400,libfile='lib2.pkl',onlytr=None,quiet=False):
    T0=time.time();H=Homog(pts,r,xs,ys,4,hom);n=len(pts)
    for T,U in I.combinations(mem,2): H.free(T,U)
    tab=[H.chi(f) for f in I.combinations(range(n),4)];nv=len(H.names)-1
    fn=f'/tmp/{name}.txt'
    with open(fn,'w') as F: F.write(f'{n} {nv}\n'+' '.join(map(str,tab)))
    P=subprocess.Popen(['./cdcl',fn,'1',str(seed),FULL],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    log=open(f'/tmp/{name}.added','w')
    def addc(c): P.stdin.write('C '+' '.join(map(str,c))+' 0\n')
    for c in H.clauses: addc(c)
    ix={};arr=np.zeros((n,)*4,dtype=np.int32)
    for f in I.combinations(range(n),4):
        l=H.chi(f)
        for p in I.permutations(range(4)): arr[tuple(f[i] for i in p)]=parity(p)*l
    trs={k:[] for k in shapes}
    for tr in I.combinations(mem,3) if onlytr is None else onlytr:
        k=shape(tr)
        if k in trs: trs[k].append(tr)
    random.seed(seed)
    CAP={'one':4000,'disj':1500,'star':3000,'path':20000,'closed':20000}
    ims={}
    for k in shapes:
        L=trs[k]; 
        if len(L)>CAP[k]: L=random.sample(L,CAP[k])
        ims[k]=[(tr,images(tr)) for tr in L]
    M={k:np.array([im for tr,ii in ims[k] for im in ii]) for k in shapes}
    if not quiet: print(name,'pts',n,'mem',len(mem),'vars',nv,'of',len(tab),'free cl',len(H.clauses),{k:len(trs[k]) for k in shapes},'%.0fs'%(time.time()-T0),flush=True)
    lifters={};it=0;nadd=0
    for k in shapes: lib.setdefault(k,set())
    rng=np.random.default_rng(seed)
    while True:
        left=budget-(time.time()-T0)
        if left<=0: P.kill();return 'time',None,H
        P.stdin.write(f'S {left}\n');P.stdin.flush();res=P.stdout.readline().split()
        if not res: return 'crash',None,H
        if res[0]!='SAT': 
            if not quiet: print(name,'RESULT',res,'it',it,'%.0fs'%(time.time()-T0),'lib',{k:len(v) for k,v in lib.items()},flush=True)
            P.kill();return res[0].lower(),None,H
        bits=np.array([0]+[int(ch) for ch in P.stdout.readline().strip()],dtype=np.int8)
        truth=lambda A:(bits[np.abs(A)]==1)==(A>0)
        it+=1;viol=0;newl=0
        # violated library clauses
        for k in shapes:
            if not len(M[k]): continue
            for cl in list(lib[k]):
                lits=np.stack([arr[M[k][:,f[0]],M[k][:,f[1]],M[k][:,f[2]],M[k][:,f[3]]] for f,b in cl],1)
                want=np.array([b for f,b in cl]);tv=truth(lits)==want
                for sg in (1,-1):
                    bad=np.nonzero(tv.all(1) if sg==1 else (~tv).all(1))[0]
                    if len(bad)>per: bad=rng.choice(bad,per,replace=False)
                    for i in bad:
                        c=[int(-sg*l) if w else int(sg*l) for l,w in zip(lits[i],want)]
                        addc(sorted(set(c)));viol+=1
        if viol==0:
            for k in shapes:
                L=ims[k][:];random.shuffle(L);seen=set()
                for tr,im in L:
                    if newl>=maxnew: break
                    nn,loc=pattern(k,tr,im[0])
                    if k not in lifters: lifters[k]=Lifter(nn,loc)
                    sg={f:bool(truth(arr[tuple(im[0][i] for i in f)])) for f in I.combinations(range(nn),4)}
                    key=tuple(sg.values())
                    if key in seen: continue
                    seen.add(key);c=lifters[k].core(sg)
                    if c is not None: lib[k].add(tuple(sorted(c)));newl+=1
                    if time.time()-T0>budget: break
            pickle.dump(lib,open(libfile,'wb'))
        nadd+=viol
        if not quiet and (it%10==1 or newl or not viol): print(name,it,res,'viol',viol,'new',newl,'lib',{k:len(v) for k,v in lib.items()},'%.0fs'%(time.time()-T0),flush=True)
        if viol==0 and newl==0:
            if time.time()-T0>budget: P.kill();return 'time',None,H
            print(name,'RESULT sat',shapes,'%.0fs'%(time.time()-T0),flush=True);P.kill();return 'sat',(bits,arr),H
if __name__=='__main__':
    name=sys.argv[1];r=int(sys.argv[2]);xs=range(int(sys.argv[3]));ys=range(int(sys.argv[4]));hom=sys.argv[5]=='1';shapes=sys.argv[6].split(',');bud=float(sys.argv[7])
    try: lib=pickle.load(open('lib2.pkl','rb'))
    except Exception: lib=pickle.load(open('lib_a.pkl','rb'))
    pts,mem=grid(r,xs,ys)
    res=drive(name,pts,mem,r,xs,ys,hom,shapes,bud,lib)
    print(name,res[0]);pickle.dump((res[0],res[1],pts),open(f'/tmp/{name}.pkl','wb'))
