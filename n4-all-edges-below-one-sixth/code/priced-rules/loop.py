# loop: fixed point with given weights <-> own attack on the violating stars. loop.py START.pat WEIGHTS EPS OUT.pat seconds [open D C0]
import sys,subprocess,time,os,pickle
from concurrent.futures import ProcessPoolExecutor
import sat,attack,brute
from shrink import sub
start,wt,eps,out,tmax=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],float(sys.argv[5]); NP=int(os.environ.get('NP','2')); extra=sys.argv[6:]
def job(a):
    Q,par=a
    try: return attack.test(Q,par,60)
    except Exception as e: return repr(e)
def canon(Q):
    """same part up to turning, reversal, exchange of the ends"""
    best=None;n=Q.n
    for m in range(2):
        for r in range(n):
            f=lambda c:((c if not m else -c)+r)%n
            for sw in (0,1):
                e=lambda s:s if not sw else 'pq'['qp'.index(s)]
                T=tuple(sorted(tuple(sorted(f(c) for c in t)) for t in Q.tets)); O=[]
                for o in Q.objs:
                    if o[0]=='S': O.append('S%s'%sorted(map(f,o[1])))
                    else: O.append('%s%s%s%s'%(o[0],e(o[1]),sorted(map(f,o[2])),(o[3] if o[3][0]!='1' else '1:%d'%f(int(o[3][2:]))) if o[0]=='T' else ''))
                k=(T,tuple(sorted(O)))
                if best is None or k<best: best=k
    return best
def main():
    t0=time.time()
    if not os.path.exists(out): open(out,'w').write(open(start).read())
    cf=out+'.done'; done=pickle.load(open(cf,'rb')) if os.path.exists(cf) else {}
    with ProcessPoolExecutor(NP) as ex:
        while time.time()-t0<tmax:
            t1=time.time()
            cmd=['./starfix','fix',out,wt,'eps',eps,'stopbelow',eps,'want','60','trees']+extra
            r=subprocess.run(cmd,capture_output=True,text=True,env={**os.environ,'OMP_NUM_THREADS':str(NP)})
            L=r.stdout.splitlines()
            fin=[l for l in L if l.startswith(('FIXED','STOPPED'))]; st=[(int(l.split()[2]),l,L[i+1]) for i,l in enumerate(L) if l.startswith('star') and i+1<len(L) and L[i+1].startswith('tree')]
            print('%.0fs'%(time.time()-t0),fin,r.stderr.splitlines()[-1] if r.stderr else '','(%.0fs)'%(time.time()-t1),flush=True)
            if not st:
                print('NOTHING BELOW'); break
            st.sort(); PS=sat.read(out); idx=max([p.idx for p in PS])+1; got=0
            for k,sl,tl in st[:6]:
                P,k,T4,F,neg,surf,fe=attack.star(tl)
                assert set(map(frozenset,brute.tree(F[0],F[1],range(k))))==set(T4)
                hit=[X.idx for X in PS if brute.occurs(X,k,T4,F,neg,surf)]
                if hit and hit[0]>=0 and not got: print('  !! program star contains',hit); return
                if hit: continue
                found=None
                for par,mx in ((False,5),(False,6),(True,4),(False,7),(True,6),(True,7)):
                    for r_ in ((range(1,mx+1)) if mx<=5 else (mx,)):
                        c={}
                        for ns in attack.parts(P,r_):
                            Q=sub(P,ns)
                            if not [o for o in Q.objs if o[0]!='S']: continue
                            ke=(canon(Q),par)
                            if ke not in done: c[ke]=Q
                        ks=list(c)
                        for i in range(0,len(ks),8*NP):
                            B=ks[i:i+8*NP]
                            for ke,v in zip(B,ex.map(job,[(c[x],par) for x in B])):
                                if v is True:
                                    if found is None: found=(c[ke],par,r_)
                                else: done[ke]=v
                            if found: break
                        if found: break
                    if found: break
                if not found: print('  RESISTS',sl,'\n  ',tl[:0],flush=True); open(out+'.resist','a').write(sl+'\n'+tl+'\n'); continue
                Q=attack.slim(found[0],found[1]); attack.write(Q,idx,out); PS=sat.read(out); got+=1
                print('  new',idx,'from k',k,sl.split()[6],'size',found[2],'par' if found[1] else 'nopar',Q.tets,Q.objs,flush=True); idx+=1
            pickle.dump(done,open(cf,'wb'))
            if not got: print('no new pattern'); break
main()
