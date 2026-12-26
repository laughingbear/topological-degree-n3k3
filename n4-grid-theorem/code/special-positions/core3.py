import std,sys,random,time
import itertools
full=std.cellsof('grid',3,3);t0=time.time()
def cell(t): return (t[1][1],t[2][1])
# single deletions up to symmetry (transpose, 180 turn)
reps=[(0,2),(0,1),(0,0),(1,1)]
cur=full
for c in reps:
    X,lm,L=std.search([t for t in full if cell(t)!=c],30,3000)
    print('without',c,'FEASIBLE' if X is not None else 'not found',len(L),'least %.3g'%min(L),'%.0fs'%(time.time()-t0),flush=True)
