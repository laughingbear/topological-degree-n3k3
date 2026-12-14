"""P420 supervisor: C1-C4 (resumable packing-scored climbs, restarted up to 5 times after a crash).
usage: python p420/sup420.py   (cwd work/)   - rerun it after any failure: C1-C4 resume from their state files."""
import subprocess, sys, time, os, json
HOURS = 2.0
JOBS = [['C1', '5', '4201', str(HOURS), 'rand'], ['C2', '5', '4202', str(HOURS), 'samples'], ['C3', '6', '4203', str(HOURS), 'samples', '300'], ['C4', '6', '4204', str(HOURS), 'rand', '300']]
L = open('p420/out/sup420.log', 'a')
def log(s): L.write(time.strftime('%H:%M:%S ') + s + '\n'); L.flush(); os.fsync(L.fileno())
log('# command: python p420/sup420.py   (cwd work/)   pid %d' % os.getpid())
def done(tag):
    f = 'p420/out/state_%s.json' % tag
    return os.path.exists(f) and json.load(open(f))['elapsed'] >= HOURS * 3600 - 1
procs = {}; tries = {j[0]: 0 for j in JOBS}
def launch(j):
    procs[j[0]] = subprocess.Popen([sys.executable, 'p420/h420.py'] + j, stdout=subprocess.DEVNULL, stderr=open('p420/out/err_%s.txt' % j[0], 'a'))
    log('launched %s (attempt %d) pid %d' % (j[0], tries[j[0]] + 1, procs[j[0]].pid))
for j in JOBS:
    if done(j[0]): log('%s already complete; skipped' % j[0])
    else: launch(j)
b4 = None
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
