"""P419 supervisor: B1-B3 (resumable climbs, restarted up to 5 times after a crash) and B4 (P417's chirotope walk, not resumable).
usage: python p419/sup419.py   (cwd work/)   - rerun it after any failure: B1-B3 resume from their state files."""
import subprocess, sys, time, os, json
HOURS = 3.0
JOBS = [['B1', '5', '4191', str(HOURS), 'rand'], ['B2', '5', '4192', str(HOURS), 'samples'], ['B3', '6', '4193', str(HOURS), 'samples', '300']]
L = open('p419/out/sup419.log', 'a')
def log(s): L.write(time.strftime('%H:%M:%S ') + s + '\n'); L.flush(); os.fsync(L.fileno())
log('# command: python p419/sup419.py   (cwd work/)   pid %d' % os.getpid())
def done(tag):
    f = 'p419/out/state_%s.json' % tag
    return os.path.exists(f) and json.load(open(f))['elapsed'] >= HOURS * 3600 - 1
procs = {}; tries = {j[0]: 0 for j in JOBS}
def launch(j):
    procs[j[0]] = subprocess.Popen([sys.executable, 'p419/h419.py'] + j, stdout=subprocess.DEVNULL, stderr=open('p419/out/err_%s.txt' % j[0], 'a'))
    log('launched %s (attempt %d) pid %d' % (j[0], tries[j[0]] + 1, procs[j[0]].pid))
for j in JOBS:
    if done(j[0]): log('%s already complete; skipped' % j[0])
    else: launch(j)
t0 = time.time(); b4 = None
if not os.path.exists('p419/out/B4_started'):
    open('p419/out/B4_started', 'w').write(time.strftime('%H:%M:%S'))
    wall = int(HOURS * 3600)
    cmd = [sys.executable, 'p418/fable/code/walkLP417.py', 'X', '12', str(wall), '41901', 'p418/fable/out/starts417_k5.json', 'p419/out/walkLPX_N12_s41901', '300']
    open('p419/out/jobs419.cmd', 'a').write(time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()) + '  ' + ' '.join(cmd) + '\n')
    b4 = subprocess.Popen(cmd, stdout=open('p419/out/walkLPX_N12_s41901.stdout', 'a'), stderr=subprocess.STDOUT); log('launched B4 (walkLP417 X 12, wall %d s) pid %d' % (wall, b4.pid))
else: log('B4 was started before; not relaunched (not resumable)')
while procs or (b4 is not None and b4.poll() is None):
    time.sleep(15)
    if b4 is not None and b4.poll() is not None: log('B4 finished rc %s' % b4.returncode); b4 = None
    for j in JOBS:
        p = procs.get(j[0])
        if p is None or p.poll() is None: continue
        rc = p.returncode; del procs[j[0]]
        if rc == 0: log('%s finished rc 0' % j[0])
        elif tries[j[0]] < 5: tries[j[0]] += 1; log('%s exited rc %s; resuming' % (j[0], rc)); launch(j)
        else: log('%s exited rc %s; giving up after 5 restarts' % (j[0], rc))
log('all workers finished')
