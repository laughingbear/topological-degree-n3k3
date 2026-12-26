import sys,time
from homog import *
r=int(sys.argv[1]);t=int(sys.argv[2]);T0=time.time()
pts,mem=grid(r,range(t),range(t));H=Homog(pts,r,range(t),range(t),4,True)
for T,U in I.combinations(mem,2): H.free(T,U)
nf=len(H.clauses);H.GP()
print('pts',len(pts),'mem',len(mem),'vars',len(H.names)-1,'free',nf,'gp',H.ngp,'cl',len(H.clauses),'%.0fs'%(time.time()-T0),flush=True)
s=z3.SolverFor("QF_FD");V=[None]+[z3.Bool(f'v{i}') for i in range(1,len(H.names))]
H.dimacs('/tmp/r4.cnf')
# variables of the single-column windows
one=[i for i in range(1,len(H.names)) if len(H.names[i][0][1])<=1]
print('one-column vars',len(one))
s.from_file('/tmp/r4.cnf')
n=0
while time.time()-T0<float(sys.argv[3]):
    t1=time.time();res=s.check()
    if res!=z3.sat: print(res);break
    m=s.model();val={}
    for d in m.decls():
        nm=d.name(); val[int(nm.split('!')[-1])]=z3.is_true(m[d])
        if n==0 and len(val)==1: print('name form',nm)
        if val: dd=getattr(s,'dd',{}) 
    n+=1
    if n==1: D={int(d.name().split('!')[-1]):d for d in m.decls()}
    print(n,'%.1fs'%(time.time()-t1),''.join('+' if val.get(i) else '-' for i in one),flush=True)
    s.add(z3.Or([D[i]() != z3.BoolVal(bool(val.get(i))) for i in one if i in D]))
