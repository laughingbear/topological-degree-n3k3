# least total price (units) that rescues a pattern: rho(P). Level 3 pairs cost W3[role], level 2 pairs W2[role]; level 0,1 hard
import gp,sat,sys,json,collections,time
from concurrent.futures import ProcessPoolExecutor
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
R=gp.ROLES
class PT(gp.PG):
    def boundtot(s,t):
        """total < = t"""
        l=[];cl=[];top=s.L.V.n+1
        for y,b in s.br.items():
            l.append(y)
            for _ in range(b[4]-1): top+=1; cl.append([-y,top]); l.append(top)
        enc=CardEnc.atmost(lits=l,bound=t,top_id=top,encoding=EncType.kmtotalizer); s.C=s.C+enc.clauses+cl; s.L.V.n=max(top,enc.nv)+1
    def breaks(s): return [s.br[y][:4]+(s.br[y][4],) for y in s.br if s.val(y) and s.really(y)]
    def really(s,y): return True
def rho(P,W3=None,W2=None,cap=8,tmax=150,start=0,W4=None):
    WT={(3,r):(W3 or {}).get(r,1) for r in R}; WT.update({(2,r):(W2 or {}).get(r,4) for r in R})
    if W4: WT.update({(4,r):w for r,w in W4.items()})
    t=start
    while t<cap:
        M=PT(P,WT,{(1,r) for r in R}); M.boundtot(t); q=M.run(tmax)
        if q!='IMPOSSIBLE': return t,q,[(b[0],b[1],b[2],b[3]) for b in M.breaks()]
        t+=1
    return t,'cap',[]
if __name__=='__main__':
    PS=[p for p in sat.read(sys.argv[2] if len(sys.argv)>2 else 'patterns.pat') if p.n in map(int,sys.argv[1].split(','))]
    with ProcessPoolExecutor(2) as ex:
        for p,o in zip(PS,ex.map(rho,PS)): print(p.idx,p.n,len(p.tets),'rho',o[0],o[1],o[2],flush=True)
