from z3 import *
import sat2,sys,random,time
p,m,opt,seed=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]);random.seed(seed)
cells=[(j,k) for j in range(p) for k in range(m)];o=cells[:];random.shuffle(o);t0=time.time()
for c in o:
    d=[x for x in cells if x!=c]
    r=sat2.run(p,m,d,None,opt,60)[0]
    if r=='unsat': cells=d
    print(c,r,'%.0fs'%(time.time()-t0),flush=True)
print('CORE',len(cells));print('\n'.join(''.join('x' if (j,k) in cells else '.' for k in range(m)) for j in range(p)))
