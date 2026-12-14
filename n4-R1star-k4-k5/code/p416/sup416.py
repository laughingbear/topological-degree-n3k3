"""P416 supervisor: runs the workers, restarts a crashed one (resume) up to 5 times, logs everything.
usage: python p416/sup416.py   (cwd work/)   - rerun it after any failure: every worker resumes from its state file."""
import subprocess, sys, time, os, json
JOBS = [['sweep', 'A1', '3', '4161', '2'], ['sweep', 'A2', '3', '4162', '2'], ['climb', 'B1', '4', '4163', '2', 'rand'], ['climb', 'B2', '4', '4164', '2', 'samples']]
L = open('p416/out/sup416.log', 'a')
def log(s): L.write(time.strftime('%H:%M:%S ') + s + '\n'); L.flush(); os.fsync(L.fileno())
log('# command: python p416/sup416.py   (cwd work/)   pid %d' % os.getpid())
def done(tag):
    st = 'p416/out/state_%s.json' % tag
    if not os.path.exists(st): return False
    s = json.load(open(st)); return s['elapsed'] >= 2 * 3600 - 1
procs = {}; tries = {j[1]: 0 for j in JOBS}
def launch(j):
    procs[j[1]] = subprocess.Popen([sys.executable, 'p416/h416.py'] + j, stdout=subprocess.DEVNULL, stderr=open('p416/out/err_%s.txt' % j[1], 'a'))
    log('launched %s (attempt %d) pid %d' % (j[1], tries[j[1]] + 1, procs[j[1]].pid))
for j in JOBS:
    if done(j[1]): log('%s already complete; skipped' % j[1])
    else: launch(j)
while procs:
    time.sleep(15)
    for j in JOBS:
        p = procs.get(j[1])
        if p is None or p.poll() is None: continue
        rc = p.returncode; del procs[j[1]]
        if rc == 0: log('%s finished rc 0' % j[1])
        elif tries[j[1]] < 5: tries[j[1]] += 1; log('%s exited rc %s; resuming' % (j[1], rc)); launch(j)
        else: log('%s exited rc %s; giving up after 5 restarts' % (j[1], rc))
log('all workers finished')
