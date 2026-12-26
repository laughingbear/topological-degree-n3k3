# starfix WITH node table against own matcher + own sign search
import pickle,subprocess,os
from collections import Counter
from match import *; from node_t import signs_ok
A=pickle.load(open('adv_1.pkl','rb')); o=subprocess.run(['./starfix','eval','final137.pat'],cwd='w220',input=open('adv_1.txt').read(),capture_output=True,text=True,env=dict(os.environ,OMP_NUM_THREADS='1')).stdout.split(); C=Counter()
for (i,mo,W,c,neg,surf,h),x in zip(A,o):
    S=Star(W,c); S.neg=neg;S.surf=surf; C[bool(h),signs_ok(S),x]+=1
print('(pattern inside, signs possible, starfix lets through):',dict(C))
