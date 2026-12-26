import sys,time,copy
from signmodel import *
"""python3 check_patterns.py FILE.pat [first last] [--controls] [--border] [--nofan]"""
if __name__=='__main__':
    a=[x for x in sys.argv[1:] if x[0]!='-'];P=read_patterns(a[0]);ctl='--controls' in sys.argv
    if len(a)>1: P=P[int(a[1]):int(a[2])+1]
    Geo.border='--border' in sys.argv
    Model.fan='--nofan' not in sys.argv
    fail=[]
    for pt in P:
        t=time.time();M=Model(pt);r=M.solve()
        print('pattern',pt.id,'n',pt.n,'nodes',len(pt.nodes),'rho',pt.rho,'PROVED' if not r else 'FAILS (sign model has a solution with charges < rho)','it',M.it,'lemmas',M.lem,'%.1fs'%(time.time()-t),flush=True)
        if r:
            fail.append(pt.id);print('   charged facts in solution:',[k for k,b in M.charge.items() if M.m[b-1]>0])
        M.close()
        if ctl and not r:
            res=[]
            for i in range(len(pt.obj)):
                q=copy.copy(pt);q.obj=pt.obj[:i]+pt.obj[i+1:];M=Model(q);res.append('possible' if M.solve() else 'still-impossible');M.close()
            if pt.rho<3:
                M=Model(pt,rho=pt.rho+1);res.append('rho+1:'+('possible' if M.solve() else 'still-impossible'));M.close()
            print('   controls',res,flush=True)
    print('TOTAL',len(P),'failed',fail)
