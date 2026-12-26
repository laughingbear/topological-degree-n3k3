from om3 import *
for tag,ln in (('10 members, pair rules only',(2,)),('10 members, circle rules only',(3,)),('10 members, both',(2,3))):
    o=OM(4,3); o.skip=('q0','q5'); o.mem=[m for m in o.mem if o.name[m[1]] not in o.skip]; v0=o.violated
    o.violated=lambda M,per,v0=v0,ln=ln:[z for z in v0(M,99) if len(z[2]) in ln]
    print(tag,end=': ',flush=True); run(o,60,verbose=False)
base=OM(4,3); L=[m for m in base.mem if base.name[m[1]] not in ('q0','q5')]
for i,d in enumerate(L):
    o=OM(4,3); o.skip=('q0','q5'); o.mem=[m for m in L if m!=d]; print('10 without',[o.name[z] for z in d],end=': ',flush=True); run(o,40,verbose=False)
