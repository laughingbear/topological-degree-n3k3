
import subprocess, sys, os, time
while not os.path.exists('p404/out/flip404d.done'): time.sleep(5)
for tag, mf in (('K9c0',2),('s914',2)):
    cmd=[sys.executable,'p404/flip404.py','p404/out/g1cert_%s.json'%tag,'p404/out/flip404d2_%s.json'%tag,'p404/out/flip404d2_%s.log'%tag,str(mf)]
    open('p404/out/flip404.cmd','a').write('python '+' '.join(cmd[1:])+'  (cwd work/; rerun with retrying gordan)\n')
    subprocess.run(cmd)
open('p404/out/flip404d2.done','w').write('done')
