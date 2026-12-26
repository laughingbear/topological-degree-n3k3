# multipliers <-> dynamic program sf4 (damage prices 1,2,3 = level-3 unit; unclean triangle weight OM)
import sys,subprocess,os,time,json,math,pickle
from lpdp import M,W
import highspy,numpy as np
DEL=float(os.environ.get('DEL','1e-5'))
def dp(pat,x,DM,OM,scale,want=16,stop=-1,trees=False,tmax=900,unclean=True):
    w=[-math.floor(x['c0']*scale)]+[math.floor((x[n]-DEL)*scale) for n in W]+[int((OM-DEL)*scale)]
    fn='wtmp%d.txt'%os.getpid(); open(fn,'w').write(' '.join(map(str,w)))
    env={**os.environ,'DMG':','.join(str(int(d*scale)) for d in DM),'OMP_NUM_THREADS':'2'}
    if unclean: env['UNCLEAN']='1'
    r=subprocess.run(['./sf4','fix',pat,fn,'eps',str(stop),'stopbelow',str(stop),'want',str(want)]+(['trees'] if trees else []),capture_output=True,text=True,env=env,timeout=tmax)
    out=[]; fin=None; L=r.stdout.splitlines()
    for i,l in enumerate(L):
        if l.startswith('star'):
            a=l.split(); j=a.index(':'); out.append((int(a[2]),int(a[6]),tuple(map(int,a[8:11])),list(map(int,a[j+1:])),L[i+1] if trees and i+1<len(L) and L[i+1].startswith('tree') else None))
        elif l.startswith(('FIXED','STOPPED')): fin=l
    if fin is None: print(r.stderr[-500:])
    return out,fin
class M4(M):
    def __init__(s,box,c0): 
        super().__init__(box); s.h.changeColBounds(s.ix['c0'],c0,c0)
    def star4(s,fe,nd,DM,OM):
        d=sum(a*b for a,b in zip(nd,DM))+OM*fe[10]
        return s.star(fe[:10],round(d,6))
def loop(pat,DM,OM,box=60,c0=2.0,scale=2000,tmax=1500,m=None,tolr=0.02,verbose=10,unclean=True):
    m=m or M4(box,c0); t0=time.time(); it=0
    while time.time()-t0<tmax:
        x=m.solve(); it+=1; tol=max(2,int(scale*abs(x['eps'])*tolr)+12)
        st,fin=dp(pat,x,DM,OM,scale,stop=-tol,unclean=unclean); add=sum(m.star4(fe,nd,DM,OM) for k,F,nd,fe,tr in st)
        if it%verbose==1 or not add: print('it',it,'eps %.5f'%x['eps'],fin,'new',add,'%.0fs'%(time.time()-t0),flush=True)
        if not add: return x,m,True
    return x,m,False
if __name__=='__main__':
    OM=float(sys.argv[2]); x,m,ok=loop(sys.argv[1],[1,2,3],OM,tmax=float(sys.argv[3]),unclean=OM<50)
    print(ok,{k:round(v,4) for k,v in x.items()}); pickle.dump(x,open('x4.pkl','wb'))
