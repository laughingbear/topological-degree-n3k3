from t2 import *
cs=[list(map(int,l.split()[:-1])) for l in open('t2.cnf') if l[0]!='p']
s=Glucose4(with_proof=True)
for c in cs:s.add_clause(c)
print('glucose',s.solve());p=s.get_proof();open('t2.drup','w').write('\n'.join(p)+'\n');print('proof lines',len(p))
