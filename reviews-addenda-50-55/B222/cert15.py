# own encoder: final clause list (with learned facts) and every learned fact -> cadical proof -> drat-trim, for 15 patterns (random + the largest + all with parity)
import random,subprocess,os,time
from pats import *; from mysat import M
CAD='/home/claude/gap1/main/cadical/build/cadical';DT='/home/claude/gap1/main/drat-trim/drat-trim'; D='/tmp/b222c'; os.makedirs(D,exist_ok=True)
def prove(cl,nv,core=False):
    f=D+'/a.cnf'; open(f,'w').write('p cnf %d %d\n'%(nv,len(cl))+'\n'.join(' '.join(map(str,c))+' 0' for c in cl)+'\n')
    r=subprocess.run([CAD,'-q','--no-binary',f,D+'/a.drat'],capture_output=True).returncode
    if r!=20: return False,None
    o=subprocess.run([DT,f,D+'/a.drat','-t','3000']+(['-c',D+'/core'] if core else []),capture_output=True,text=True).stdout; ok='s VERIFIED' in o or 'trivial UNSAT' in o
    return ok,({tuple(sorted(map(int,l.split()[:-1]))) for l in open(D+'/core') if l[0] not in 'pc'} if core and ok and os.path.exists(D+'/core') else None)
P=read(); rnd=random.Random(20261225); sel=sorted(set(rnd.sample([i for i in range(137) if i not in (61,105,106,107)],11))|{61,105,106,107}); print('chosen',sel,flush=True)
for i in sorted(sel,key=lambda i:(P[i]['n'],i)):
    p=P[i]; t0=time.time(); tok,ring,rown,W,own=info(p); res=None
    for par in ((False,) if p['mode']=='nopar' else (True,)):
        for T in (tok,tok+W):
            m=M(p['n'],ring,rown,par); m.start(); r=m.solve(T,3000)
            if r is not None: res=T;break
    assert res; al=[[m.T(k)] for k in res]; F=[(T,z,c,[-x for x in c]+[m.E(T,z)]) for T,z,c in m.facts]
    if os.path.exists(D+'/core'): os.remove(D+'/core')
    ok,core=prove(m.A+al+[f[3] for f in F],m.nv,True); use=[f for f in F if core is None or tuple(sorted(f[3])) in core]; bad=0
    for T,z,c,_ in use: bad+=not prove(m.B+[[x] for x in c]+[[z*m.o(*T,m.R)]],m.nv)[0]
    print(i,'n',p['n'],p['mode'],'final','VERIFIED' if ok else 'FAILED','facts used',len(use),'of',len(F),'not verified',bad,'%.0fs'%(time.time()-t0),flush=True)
