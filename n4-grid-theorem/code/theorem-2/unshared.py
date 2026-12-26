# control: same homogeneity, same rules, but hubs NOT shared (hub label = pair (row letter, column letter)): real circle-free examples exist, so must be SAT.
# to keep it small: 3 rows and 3 columns out of the 4 (00,01,11 / 00,10,11) -> 9 hubs; and the shared version of the same subset for comparison
import sys,json
import homog
from homog import *
import drv,pickle
lib={k:set(tuple((tuple(f),b) for f,b in c) for c in v) for k,v in json.load(open('library.json')).items()}
R=[(0,0),(0,1),(1,0),(1,1)]
def build(rows,cols,shared):
    enc=(lambda x,y:x-y) if shared else (lambda x,y:10*x+y)
    A=sorted({tuple(enc(x,y) for x,y in zip(u,v)) for u in rows for v in cols})
    pts=[('a',l) for l in A]+[('b',l) for l in rows]+[('c',l) for l in cols];ix={p:i for i,p in enumerate(pts)}
    return pts,[(ix['a',tuple(enc(x,y) for x,y in zip(u,v))],ix['b',u],ix['c',v]) for u in rows for v in cols],enc
def red(enc):
    def reduce_labels(pts,r,xs,ys):
        cols=[];seen=set()
        for p in range(r):
            col=tuple(l[p] for _,l in pts)
            if col in seen: continue
            seen.add(col)
            if not any(all((l[p]==x if ty=='b' else l[p]==y if ty=='c' else l[p]==enc(x,y)) for ty,l in pts) for x in xs for y in ys): cols.append(col)
        return [(ty,tuple(c[i] for c in cols)) for i,(ty,_) in enumerate(pts)]
    return reduce_labels
drv.FULL='1'
for rows,cols,sh in ((R[:3],R[:3],0),(R[:3],R[:3],1),([R[0],R[1],R[3]],[R[0],R[1],R[3]],0),([R[0],R[1],R[3]],[R[0],R[1],R[3]],1),(R,R[:3],1),(R,[R[0],R[1],R[3]],1),(R,[R[0],R[2],R[3]],1)):
    pts,mem,enc=build(rows,cols,sh);homog.reduce_labels=red(enc)
    r=drv.drive('u',pts,mem,2,range(2),range(2),True,['path','one'],60,{k:set(v) for k,v in lib.items() if v},maxnew=0,libfile='/tmp/junk.pkl',quiet=True)
    print(rows,cols,'hubs shared' if sh else 'hubs separate',len(pts),'points:',r[0],flush=True)
