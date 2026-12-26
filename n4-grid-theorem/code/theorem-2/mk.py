import pickle,sys
from indep import *
lib={k:[] for k in ('path','one')}
for fn in ('lib_a.pkl','lib2.pkl'):
    for k,v in pickle.load(open(fn,'rb')).items():
        if k in lib: lib[k]+= [c for c in sorted(v) if c not in lib[k]]
use=sys.argv[1].split(',')
json.dump({k:lib[k] for k in lib},open('library.json','w'))
G=gpclauses();F=freeclauses();C=circleclauses({k:(lib[k] if k in use else []) for k in lib}) if use!=['none'] else {}
allc=[('gp',c) for c in sorted(G)]+[('free',c) for c in sorted(F)]+[('circ%s%d'%C[c],c) for c in sorted(C)]
print('vars',len(roots),'gp',len(G),'free',len(F),'circle',len(C))
with open(sys.argv[2],'w') as f:
    f.write(f'p cnf {len(roots)} {len(allc)}\n')
    for t,c in allc: f.write(' '.join(map(str,c))+' 0\n')
pickle.dump([t for t,c in allc],open(sys.argv[2]+'.tags','wb'))
