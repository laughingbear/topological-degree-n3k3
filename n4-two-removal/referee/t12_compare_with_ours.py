"""Comparison (NOT independent): run the authors' ours/t2enc.py and ours/views.py on a grid and compare each answer with
the referee's own encoder/solver answers recorded in log_small.txt, log_p1.txt, log_p2.txt, log_p3.txt."""
import sys, re, glob, time
OURS = sys.argv[1]
sys.path.insert(0, OURS)
import t2enc, views
ref = {}
for f in ['log_small.txt', 'log_p1.txt', 'log_p2.txt', 'log_p3.txt']:
    try:
        for line in open('/home/claude/referee/' + f):
            m = re.match(r'REF V=(\d+) mode=(\w+) B=b([+-]\d+)=\S+ d=(-?\d+) solver=\w+: (\w+)', line)
            if m: ref[(int(m[1]), m[2], int(m[3]), int(m[4]))] = m[5].lower()
    except FileNotFoundError: pass
def D(V): return (V - 1) * (V - 3) // 8 if V % 2 else (V - 2) * (V - 4) // 8
grid = []
for V in (7, 8, 9, 10, 11):
    for mode in ('none', 'adj', 'view', 'all', 'single', 'win2', 'win4'):
        for sh in (0, -1):
            if mode in ('none', 'win2', 'win4') and sh: continue
            if mode == 'all' and V > (10 if sh else 9): continue
            if mode == 'single' and V > 10: continue
            ds = range(-D(V) - 1, D(V) + 2) if mode == 'single' else range(D(V) + 2)
            for d in ds: grid.append((V, mode, sh, d))
agree = dis = miss = 0; t0 = time.time()
for (V, mode, sh, d) in grid:
    if (V, mode, sh, d) not in ref: miss += 1; continue
    b = (V - 3) // 2 + sh
    r = views.run(V, d, [0], b)[0] if mode == 'view' else t2enc.run(V, d, b, mode)[0]
    if r == ref[(V, mode, sh, d)]: agree += 1
    else: dis += 1; print("DISAGREEMENT", V, mode, sh, d, "ours:", r, "referee:", ref[(V, mode, sh, d)], flush=True)
print("queries compared: %d agree, %d disagree, %d not in referee logs (skipped); %.0f s" % (agree, dis, miss, time.time() - t0))
