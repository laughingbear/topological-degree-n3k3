# proof files for table2.txt: for each type "no other signs of the glued triangles than the listed ones" and each learned fact used
import sys,tempfile
from nodetab2 import *
sys_argv=sys.argv; sys.argv=['cert.py']
src=open('cert.py').read().replace('\nmain()','\n'); exec(src)
i0,n=int(sys_argv[1]),int(sys_argv[2]); d=tempfile.mkdtemp(); T={int(l.split()[0]):l.split()[3:] for l in open('table2.txt')}
types=ok=facts=bad=0
for i,c in enumerate(cases()):
    if i%n!=i0: continue
    g,M=allowed(c); L=M.L; assert [''.join(map(str,x)) for x in g]==T[key(*c)]
    lits=[]
    for f in range(4):
        if c[3][f]==0:
            t=tuple(sorted(x+2 for x in FC[f])); lits+=[L.s(0,*t),-L.s(1,*t)]
    lc=[tuple(sorted([-x for x in core]+[L.N(TT,sg)])) for TT,sg,core in M.learned]
    o,used=prove(M.C+[list(x) for x in lc]+[[-l if x else l for l,x in zip(lits,w)] for w in g],L.V.n,d,True); types+=1; ok+=o
    if not o: print('FAILED',c,flush=True); continue
    for k,x in enumerate(lc):
        if x in used:
            TT,sg,core=M.learned[k]; facts+=1; bad+=not prove(M.rclauses+[[y] for y in core]+[[sg*L.chi(*TT,M.nr)]],L.V.n,d)[0]
print('types',types,'verified',ok,'facts',facts,'not verified',bad)
