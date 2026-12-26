# writes the clause files of nnsat.py, solves with cadical, checks every refutation with drat-trim
import subprocess, nnsat, om, hashlib
from itertools import product
class Fake:
    def __init__(s,name,bootstrap_with): Fake.C=bootstrap_with
    def solve(s): return None
    def delete(s): pass
nnsat.Solver=Fake; ok=0
for g in (1,2,3,4):
    for r in product((0,1),repeat=2):
        nnsat.run(g,r); C=Fake.C; nv=max(abs(l) for c in C for l in c); f='/tmp/c.cnf'
        open(f,'w').write('p cnf %d %d\n'%(nv,len(C))+''.join(' '.join(map(str,c))+' 0\n' for c in C))
        a=subprocess.run(['cadical/build/cadical',f,'/tmp/c.drat'],capture_output=True,text=True).stdout; b=subprocess.run(['drat-trim/drat-trim',f,'/tmp/c.drat','-t','300'],capture_output=True,text=True).stdout
        v='VERIFIED' in b; ok+=v; print(g,r,nv,len(C),'UNSAT' if 's UNSATISFIABLE' in a else '??','VERIFIED' if v else 'NOT', hashlib.sha256(open(f,'rb').read()).hexdigest()[:12],flush=True)
print(ok,'of 16 verified')
