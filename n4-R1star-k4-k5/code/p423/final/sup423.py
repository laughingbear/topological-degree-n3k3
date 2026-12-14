# sup423.py — the supervisor exactly as run inline at 05:54 UTC (cell run_ytjrjsh9xqrnhkv23p95e67nmd), saved as a file for the archive
import os, subprocess, sys, time, json, hashlib, threading
os.makedirs('out', exist_ok=True)
SL = open('out/sup423.log', 'a')
def slog(*a):
    s = time.strftime('%Y-%m-%d %H:%M:%S ') + ' '.join(map(str, a)); print(s, flush=True); SL.write(s + '\n'); SL.flush()
slog('# sup423 start; python', sys.version.split()[0])
N, P = 12, 4
if not os.path.exists('out/t423_%d_hard.json' % N):
    slog('S1: python t423p1.py 12')
    r = subprocess.run([sys.executable, 't423p1.py', '12'], capture_output=True, text=True)
    slog('S1 rc', r.returncode, r.stderr[-2000:])
t = json.load(open('out/t423_%d_hard.json' % N))
raw = hashlib.sha256(open('out/t423_%d_hard.json' % N, 'rb').read()).hexdigest()
srt = hashlib.sha256(json.dumps(sorted(tuple(x) for x in t)).encode()).hexdigest()
slog('S1 tables', len(t), 'raw sha', raw, 'sorted-set sha', srt,
     'cloud raw f4bf008d...', raw.startswith('f4bf008d'), 'cloud set 5e19485a...', srt.startswith('5e19485a'))
NT = len(t)
def ndone(R):
    f = 'out/t423c_%d_part%d.jsonl' % (N, R); s = set()
    if os.path.exists(f):
        for ln in open(f):
            if ln.endswith('\n'): s.add(json.loads(ln)['k'])
    return len(s), len([k for k in range(NT) if k % P == R])
def part(R):
    for att in range(1, 8):
        slog('S2 part', R, 'attempt', att, 'start; done', ndone(R))
        with open('out/t423c_%d_part%d.stderr' % (N, R), 'a') as e:
            r = subprocess.run([sys.executable, 't423c.py', str(N), str(P), str(R)], stdout=subprocess.DEVNULL, stderr=e)
        d, tot = ndone(R); slog('S2 part', R, 'attempt', att, 'rc', r.returncode, 'done', d, 'of', tot)
        if r.returncode == 0 and d == tot: return
        time.sleep(30)
th = [threading.Thread(target=part, args=(R,)) for R in range(P)]
for x in th: x.start()
for x in th: x.join()
slog('# sup423 end')
