import pickle,subprocess,os
from collections import Counter
from match import *; from node_t import signs_ok
P=read('w220/p2.pat')
for f in ('adv_1','adv2_1','adv2_2'):
    A=pickle.load(open(f+'.pkl','rb')); A=A if f=='adv_1' else A[::3]; T=open(f+'.txt').read().strip().split('\n'); T=T if f=='adv_1' else T[::3]
    for nt in (0,1):
        env=dict(os.environ,OMP_NUM_THREADS='1'); env.update(NOTABLE='1') if nt else None
        o=subprocess.run(['./starfix','eval','p2.pat'],cwd='w220',input='\n'.join(T)+'\n',capture_output=True,text=True,env=env).stdout.split(); C=Counter()
        for a,x in zip(A,o):
            S=Star(a[2],a[3]); S.neg=a[4];S.surf=a[5]; h=any(occurs(p,S) for p in P); C[h,(nt or signs_ok(S)) and 1,x]+=1
        print(f,'node table','off' if nt else 'on',dict(C),flush=True)
