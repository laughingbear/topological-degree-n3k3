
import subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
C9='CERT:p404/out/p404_certs.json:2'; jobs=[]
for rs in (1,2): jobs += [(C9,'prepend',rs,8000,'G9_prepend_s%d'%rs), (C9+':r','prepend',rs,8000,'G9r_prepend_s%d'%rs), (C9,'both',rs,6000,'G9_both_s%d'%rs)]
cmdf=open('p404/out/jobs404b.cmd','a')
def run(j):
    seed,op,rs,E,tag=j; tag='st404b_'+tag
    cmd=[sys.executable,'p404/stack404.py',seed,op,str(rs),str(E),'p404/out/%s.json'%tag,'p404/out/%s.log'%tag]
    cmdf.write('%s  HITLEVEL=4 HITCAP=30 python %s  (cwd work/; round 3)\n'%(time.strftime('%H:%M:%S'),' '.join(cmd[1:]))); cmdf.flush()
    t=time.time(); r=subprocess.run(cmd,capture_output=True,text=True,env=dict(os.environ,HITLEVEL='4',HITCAP='30')); open('p404/out/%s.err'%tag,'w').write(r.stderr); return tag,r.returncode,time.time()-t
with ThreadPoolExecutor(2) as ex:
    for tag,rc,dt in ex.map(run,jobs): open('p404/out/runner404c.log','a').write('%s rc %d %.0f s\n'%(tag,rc,dt))
open('p404/out/runner404c.log','a').write('ALL DONE %s\n'%time.strftime('%H:%M:%S'))
