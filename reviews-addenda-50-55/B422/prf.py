import glob,subprocess,collections
from pysat.solvers import Solver
from pysat.formula import CNF
r=collections.Counter()
for f in sorted(glob.glob('cnf/*.cnf')):
    c=CNF(from_file=f)
    with Solver('g4',bootstrap_with=c.clauses,with_proof=True) as s:
        sat=s.solve(); p=None if sat else s.get_proof()
    if sat: r['SAT']+=1; print(f,'SAT'); continue
    open(f[:-4]+'.drup','w').write('\n'.join(p)+'\n')
    o=subprocess.run(['./rup',f,f[:-4]+'.drup'],capture_output=True,text=True).stdout.strip(); r[o.split()[0]]+=1; print(f,o)
# negative controls: a satisfiable file with an unrelated proof, and an empty proof
print('neg1',subprocess.run(['./rup','cnf/one_full_ab.cnf','cnf/one_full_aw.drup'],capture_output=True,text=True).stdout)
print('neg2',subprocess.run(['./rup','cnf/two_full_ov0_00.cnf','/dev/null'],capture_output=True,text=True).stdout); print(r)
