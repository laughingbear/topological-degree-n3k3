# starfix (B220) against own matcher: all patterns together, node table off
import pickle,subprocess,sys,os
from collections import Counter
f=sys.argv[1]; A=pickle.load(open(f'adv_{f}.pkl','rb')); env=dict(os.environ,NOTABLE='1',OMP_NUM_THREADS='1')
r=subprocess.run(['./starfix','eval','final137.pat'],cwd='w220',input=open(f'adv_{f}.txt').read(),capture_output=True,text=True,env=env); o=r.stdout.split(); print(r.stderr[-200:])
print('stars',len(A),len(o),Counter((bool(a[6]),x) for a,x in zip(A,o)),'(own: contains a pattern, starfix: 1 = lets it through)')
print('patterns met',len({i for a in A for i in a[6]}))
