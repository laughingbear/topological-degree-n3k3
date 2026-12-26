import subprocess,sys
from enc import *
import table as T   # rules (prints its own results again)
def run(name,cls):
    with open(name+'.cnf','w') as f:
        nv=max(abs(l) for c in cls for l in c); f.write(f'p cnf {nv} {len(cls)}\n')
        f.writelines(' '.join(map(str,c))+' 0\n' for c in cls)
    S=Solver('g4',bootstrap_with=cls,with_proof=True); r=S.solve(); 
    if r: return 'SAT'
    p=S.get_proof(); open(name+'.drup','w').write('\n'.join(p)+'\n')
    return f'UNSAT, {len(p)} proof lines; checker: '+subprocess.run(['./rup',name+'.cnf',name+'.drup'],capture_output=True,text=True).stdout.replace('\n',' | ')
def r5clauses(key):
    R=r5(key);out=[];
    class Fake:
        def add_clause(s,c): out.append(list(c))
    X=Rank5.__new__(Rank5)
    import enc
    old=enc.Solver; enc.Solver=lambda *a,**k:Fake()
    try: X.__init__(key)
    finally: enc.Solver=old
    return X,out
base={}
for k in (T.P,T.QQ): base[k]=r5clauses(k); print('rank5 base',k,len(base[k][1]),run('tmp_base',base[k][1]))
for nme,key,r,u in T.rules:
    X,cl=base[key]
    print(nme,run('rule_'+nme,cl+[[v*psign(q)*X.V[tuple(sorted(q))+(X.e,)]] for q,v in r]),flush=True)
for mode,wins in (('8',list(WIN.values())[1:]),('9',list(WIN.values()))):
    E=Enc(wins);C=set()
    for nme,key,r,u in T.rules:
        for m in BY[key]:
            for s in (1,-1): E.add([-s*v*E.L(*[m[i] for i in q]) for q,v in r],C)
    print('MAIN',mode,run('main'+mode,[list(c) for c in sorted(E.G())+sorted(E.F())+sorted(C)]),flush=True)
