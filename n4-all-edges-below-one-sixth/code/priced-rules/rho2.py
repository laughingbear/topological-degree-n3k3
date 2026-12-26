import sys,resc,sat,collections
from concurrent.futures import ProcessPoolExecutor
if __name__=='__main__':
    s1=float(sys.argv[3]); W={**resc.PR,(1,'TO'):s1}
    PS=[p for p in sat.read(sys.argv[2]) if p.n in map(int,sys.argv[1].split(','))]
    with ProcessPoolExecutor(2) as ex:
        for i,r,st,dt in ex.map(resc.rhojob,[(P,W,900) for P in PS]): print(i,r,st,'%.1fs'%dt,flush=True)
