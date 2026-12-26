import resc,sat,sys
from concurrent.futures import ProcessPoolExecutor
W={(2,'vB'):3.0,(3,'BB'):1.0}
base={(0,'TT'),(1,'vT')}
OPT={'+0TO':base|{(0,'TO')},'+0TO+1TT':base|{(0,'TO'),(1,'TT')},'+0TO+1TO':base|{(0,'TO'),(1,'TO')},'+0TO+1TT+1vO':base|{(0,'TO'),(1,'TT'),(1,'vO')},'+0TO+1TT+1TO':base|{(0,'TO'),(1,'TT'),(1,'TO')},'all':base|{(0,'TO'),(1,'TT'),(1,'vO'),(1,'TO')},'+1all-0TO':base|{(1,'TT'),(1,'vO'),(1,'TO')}}
def go(a):
    P,o=a; resc.HARD=OPT[o]; r=resc.get(P,(2,3),'t'+o).cheapest(W,cap=6.0,tmax=100); return P.idx,o,99 if r[0]=='NEVER' else round(r[1])
if __name__=='__main__':
    PS=[p for p in sat.read('patterns.pat') if p.n in (5,6)]
    with ProcessPoolExecutor(2) as ex:
        res={}
        for i,o,v in ex.map(go,[(P,o) for o in OPT for P in PS]): res[(i,o)]=v
    for o in OPT: print(o.ljust(14),' '.join('%d:%s'%(P.idx,res[(P.idx,o)]) for P in PS))
