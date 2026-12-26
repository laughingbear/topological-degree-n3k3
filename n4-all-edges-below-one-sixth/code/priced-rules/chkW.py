import sys,resc,sat,pickle
from concurrent.futures import ProcessPoolExecutor
W={(2,'vB'):1.5/30,(3,'BB'):1.5/105}
if __name__=='__main__':
    PS=[p for p in sat.read(sys.argv[2]) if p.n in map(int,sys.argv[1].split(','))]
    with ProcessPoolExecutor(2) as ex:
        for i,r,dt in ex.map(resc.job,[(P,W,(2,3),0.08,600) for P in PS]): print(i,r[0],'%.3f units'%(r[1]*70),resc and (r[2] if len(r)>2 else ''),'%.1fs'%dt,flush=True)
