import gp,sat,sys
from concurrent.futures import ProcessPoolExecutor
R=gp.ROLES; ALL={(l,r) for l in (1,2,3) for r in R}
class PT(gp.PG):
    def boundtot(s,t):
        l=list(s.br); 
        from pysat.card import CardEnc,EncType
        enc=CardEnc.atmost(lits=l,bound=t,top_id=s.L.V.n+1,encoding=EncType.kmtotalizer); s.C=s.C+enc.clauses; s.L.V.n=max(s.L.V.n+1,enc.nv)+1
def go(P):
    out=[]
    for r in R:
        M=PT(P,{(3,r):1},ALL-{(3,r)}); 
        if not M.br: continue
        M.boundtot(1); q=M.run(100)
        if q!='IMPOSSIBLE': out.append(r if q=='POSSIBLE' else r+'?')
    return out
if __name__=='__main__':
    PS=[p for p in sat.read(sys.argv[2] if len(sys.argv)>2 else 'patterns.pat') if p.n in map(int,sys.argv[1].split(','))]
    with ProcessPoolExecutor(2) as ex:
        for p,o in zip(PS,ex.map(go,PS)): print(p.idx,p.n,len(p.tets),'single level-3 breaks that rescue:',' '.join(o),flush=True)
