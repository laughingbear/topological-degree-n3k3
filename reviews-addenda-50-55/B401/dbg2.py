import sys
from signmodel import *
P=read_patterns(sys.argv[1])
if '-b' in sys.argv: Geo.border=True;sys.argv.remove('-b')
for i in sys.argv[2:]:
    pt=[x for x in P if x.id==i][0]
    M=Model(pt);assert M.solve()
    print(i,'n',pt.n,'rho',pt.rho,pt.nodes,pt.obj)
    # which single U, if forced false, makes it impossible; enumerates over lemma-complete solves
    for k,u in list(M.U.items()):
        M2=Model(pt);M2.S.add_clause([-M2.U[k]])
        if not M2.solve(): print('  needs unnamed corner beyond',k)
        M2.close()
    named=M.m
    g=lambda *t:(1 if named[abs(M.A.g(*t))-1]>0 else -1)*(1 if M.A.g(*t)>0 else -1)
    for T in I.combinations(M.N,4):
        oth=[x for x in M.N if x not in T];sd={1:[],-1:[]}
        for x in oth: sd[g(*T,x)].append(x)
        w={s:M.witness(named,T,s) is None for s in (1,-1)}
        print('   ',T,'+',sd[1],'e' if w[1] else '.','-',sd[-1],'e' if w[-1] else '.')
