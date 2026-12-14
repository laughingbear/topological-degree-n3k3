
import subprocess, sys
for tag, mf in (('s911',1),('K9c0',2),('s914',2)):
    cmd=[sys.executable,'p404/flip404.py','p404/out/g1cert_%s.json'%tag,'p404/out/flip404d_%s.json'%tag,'p404/out/flip404d_%s.log'%tag,str(mf)]
    open('p404/out/flip404.cmd','a').write('python '+' '.join(cmd[1:])+'  (cwd work/)\n')
    subprocess.run(cmd)
open('p404/out/flip404d.done','w').write('done')
