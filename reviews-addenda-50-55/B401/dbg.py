import sys
from signmodel import *
if '-b' in sys.argv: Geo.border=True;sys.argv.remove('-b')
P=read_patterns(sys.argv[1])
for i in sys.argv[2:]:
    pt=[x for x in P if x.id==i][0]
    M=Model(pt)
    us=list(M.U.items())
    print(i,'rho',pt.rho,'with all facts assumed forced:', M.S.solve(assumptions=[-u for k,u in us]))
    r=M.solve();print('real',r)
    if r:
        # minimal set of U needed true
        need=[(k,u) for k,u in us if M.m[u-1]>0]
        off=[-u for k,u in us if M.m[u-1]<0]
        ch=True;L=[u for k,u in need]
        for u in list(L):
            c=[x for x in L if x!=u]
            if M.S.solve(assumptions=[-x for k,x in us if x not in c]):
                L=c
        print('unforced blocks (p=%d q=%d):'%(pt.n,pt.n+1),[k for k,u in us if u in L])
        M.S.solve(assumptions=[-x for k,x in us if x not in L]);m=M.S.get_model()
        print('genuine?',all(M.witness(m,*k) is None for k,u in us if u in L))
