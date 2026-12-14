
import subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
jobs = []
def add(seed, op, rs, E, lvl=2, tag=None): jobs.append((seed, op, rs, E, lvl, tag))
C8 = 'CERT:p404/out/p404_certs.json:0'; C7 = 'CERT:p404/out/p404_certs.json:1'
for rs in (1,2,3):
    add(C8,'prepend',rs,12000,3,'G8_prepend_s%d'%rs); add(C8+':r','prepend',rs,12000,3,'G8r_prepend_s%d'%rs); add(C8,'both',rs,8000,3,'G8_both_s%d'%rs)
    add(C7,'prepend',rs,12000,3,'G7_prepend_s%d'%rs); add(C7+':r','prepend',rs,12000,3,'G7r_prepend_s%d'%rs); add(C7,'both',rs,12000,3,'G7_both_s%d'%rs)
for rs in (1,2):
    add('K9','replace',rs,8000); add('K9r','replace',rs,8000); add('K9r','prepend',rs,6000); add('K9','both',rs,5000); add('S911','replace',rs,5000); add('S911r','replace',rs,5000)
add('K6r','prepend',3,20000); add('K6','both',2,20000); add('K6','both',3,20000)
cmdf = open('p404/out/jobs404b.cmd','a')
def run(j):
    seed, op, rs, E, lvl, tag = j; tag = tag or 'st404_%s_%s_s%d' % (seed, op, rs)
    if not tag.startswith('st404_'): tag = 'st404b_' + tag
    cmd = [sys.executable, 'p404/stack404.py', seed, op, str(rs), str(E), 'p404/out/%s.json' % tag, 'p404/out/%s.log' % tag]
    cmdf.write('%s  HITLEVEL=%d HITCAP=30 python %s  (cwd work/)\n' % (time.strftime('%H:%M:%S'), lvl, ' '.join(cmd[1:]))); cmdf.flush()
    env = dict(os.environ, HITLEVEL=str(lvl), HITCAP='30')
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True, env=env)
    open('p404/out/%s.err' % tag, 'w').write(r.stderr)
    return tag, r.returncode, time.time() - t
with ThreadPoolExecutor(4) as ex:
    for tag, rc, dt in ex.map(run, jobs):
        open('p404/out/runner404b.log', 'a').write('%s rc %d %.0f s\n' % (tag, rc, dt))
open('p404/out/runner404b.log', 'a').write('ALL DONE %s\n' % time.strftime('%H:%M:%S'))
