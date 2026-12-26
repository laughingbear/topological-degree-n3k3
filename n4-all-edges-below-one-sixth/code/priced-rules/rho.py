# rho of every pattern with break prices 1 (level 3, both ends beyond) and 3 (level 2, T beyond p and q)
import sys,resc,sat
from concurrent.futures import ProcessPoolExecutor
W={(2,'vB'):3.0,(3,'BB'):1.0}
if __name__=='__main__':
    PS=[p for p in sat.read(sys.argv[2]) if p.n in map(int,sys.argv[1].split(','))]
    with ProcessPoolExecutor(2) as ex:
        for i,r,dt in ex.map(resc.job,[(P,W,(2,3),6.0,600) for P in PS]): print(i,99 if r[0]=='NEVER' else int(round(r[1])) if r[0]=='OK' else 6,r[0],'%.1fs'%dt,flush=True)
