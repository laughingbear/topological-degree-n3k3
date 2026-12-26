from realcheck import *
import subprocess as sp
va,vb,vx,mem,hs=load('ex/K1/eq/slot_3_3_v1noslots');o=sorted(range(9),key=lambda i:hs[i])
sl=[0]*9
for r,i in enumerate(o):sl[i]=r//3
tau=[(hs[o[2]]+hs[o[3]])/2,(hs[o[5]]+hs[o[6]])/2]
print('members in order of time (a,b):',[mem[i][:2] for i in o])
open('spec/ctl','w').write('1 3 3 9 3 9\n'+'\n'.join(f'{a} {b} {x} {s}' for (a,b,x),s in zip(mem,sl))+'\n2 0\n')
print(sp.run(['./gen','spec/ctl','cnf/ctl.cnf'],capture_output=True,text=True).stdout)
k=10**10;A=[pert(v,k) for v in va[:3]];B=[pert(v,k) for v in vb[:3]];X=[pert(v,k) for v in vx[:9]]
print('real family against its CNF: zeros, violated =',check('cnf/ctl.cnf',A+B+X+V(tau))[:2])
print('same family against the slot pattern CNF: violated =',check('run/O2_B_s0.cnf',A+B+X+V(tau))[1])
