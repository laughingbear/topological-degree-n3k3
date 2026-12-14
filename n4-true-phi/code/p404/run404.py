
import subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
jobs = []
def add(seed, op, rs, E): jobs.append((seed, op, rs, E))
for rs in (1,2,3):
    add('K6','replace',rs,20000); add('K6r','replace',rs,20000); add('K6','prepend',rs,20000); add('K6r','prepend',rs,20000); add('K6','both',rs,20000)
for rs in (1,2):
    add('K9','replace',rs,8000); add('K9r','replace',rs,8000); add('K9r','prepend',rs,6000); add('S911','replace',rs,5000); add('S911r','replace',rs,5000)
cmdf = open('p404/out/jobs404.cmd','a')
def run(j):
    seed, op, rs, E = j; tag = 'st404_%s_%s_s%d' % (seed, op, rs)
    cmd = [sys.executable, 'p404/stack404.py', seed, op, str(rs), str(E), 'p404/out/%s.json' % tag, 'p404/out/%s.log' % tag]
    cmdf.write('%s  python %s  (cwd work/)\n' % (time.strftime('%H:%M:%S'), ' '.join(cmd[1:]))); cmdf.flush()
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True)
    open('p404/out/%s.err' % tag, 'w').write(r.stderr)
    return tag, r.returncode, time.time() - t
with ThreadPoolExecutor(4) as ex:
    for tag, rc, dt in ex.map(run, jobs):
        open('p404/out/runner404.log', 'a').write('%s rc %d %.0f s\n' % (tag, rc, dt))
open('p404/out/runner404.log', 'a').write('ALL DONE %s\n' % time.strftime('%H:%M:%S'))
