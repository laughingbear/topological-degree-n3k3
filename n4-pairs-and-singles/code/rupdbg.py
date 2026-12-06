import sys
from pysat.solvers import Glucose4, Minisat22
def load(fn):
    cl=[]
    for line in open(fn):
        if line.startswith('p') or not line.strip(): continue
        cl.append([int(t) for t in line.split()[:-1]])
    return cl
for name in ('cert_SS_ge25','cert_SA_ge37'):
    cl=load(name+'.cnf'); pr=[l for l in open(name+'.drup').read().split('\n') if l.strip()]
    S=Minisat22(bootstrap_with=cl); n=0; ok=True; empty=False
    for line in pr:
        if line.startswith('d'): continue
        lem=[int(t) for t in line.split()[:-1]]; n+=1
        st,_=S.propagate(assumptions=[-l for l in lem])
        if st:   # no conflict -> not RUP
            ok=False; print(name,'lemma',n,'not RUP by propagation:',lem[:10],len(lem)); break
        if not lem: empty=True; break
        S.add_clause(lem)
    if ok and not empty:
        st,_=S.propagate(assumptions=[]); empty=not st
    print(name,f'{n} lemmas, all RUP: {ok}, empty clause: {empty}; first lines:',pr[:3])
