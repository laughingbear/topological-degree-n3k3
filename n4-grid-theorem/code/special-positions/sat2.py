import sys,time
from z3 import *
import sat
def run(p,m,cells,hub,opt='K',T=100):
    t0=time.time();X=sat.Mod(p,m,cells=cells,hub=hub,useJ='J' in opt,useK='K' in opt);X.s.set('timeout',T*1000)
    return str(X.s.check()),time.time()-t0
if __name__=='__main__':
    k=sys.argv[1]
    if k=='grid': 
        p,m=int(sys.argv[2]),int(sys.argv[3]);print(k,p,m,sys.argv[4],run(p,m,None,None,sys.argv[4]))
    if k=='hub':
        n=int(sys.argv[2]);print(k,n,sys.argv[3],run(n,n,None,lambda r,s:'*' if r==s else 'h%d%d'%(r,s),sys.argv[3]))
