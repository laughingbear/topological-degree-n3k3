#!/usr/bin/env python3
"""Compile all Lean files of this folder in the order of their imports.

    python3 build.py            # one file at a time
    python3 build.py -j 2       # two at a time (each needs several GB)
    python3 build.py --check    # afterwards: run the kernel a second time over every file (leanchecker)

Why not `lake build`: lake writes a dependency record for each file that repeats the records of all files
below it. For this folder these records grow to a gigabyte each, and lake stops with a stack overflow.
Run `lake exe cache get` first. Files that are already compiled are skipped.
"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

LIBS = ['TwoPolygons', 'LeanShapes', 'BelowSixth', 'Grid', 'Curve', 'JThm', 'Bend', 'Checks']
OUT = '.lake/build/lib/lean'
os.chdir(os.path.dirname(os.path.abspath(__file__)))
jobs = int(sys.argv[sys.argv.index('-j') + 1]) if '-j' in sys.argv else 1

src = {}
for lib in LIBS:
    for f in sorted(os.listdir(lib)):
        if f.endswith('.lean'):
            src[lib + '.' + f[:-5]] = lib + '/' + f
deps = {}
for m, f in src.items():
    imported = re.findall(r'^import\s+(\S+)', open(f, encoding='utf-8').read(), re.M)
    deps[m] = [i for i in imported if i.split('.')[0] in LIBS]
    for i in deps[m]:
        if i not in src:
            sys.exit('%s imports %s, which is not in this folder' % (m, i))

env = dict(os.environ)
env['LEAN_PATH'] = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], capture_output=True, text=True, check=True).stdout.strip()

def olean(m): return os.path.join(OUT, m.replace('.', '/') + '.olean')

def compile_one(m):
    o = olean(m)
    os.makedirs(os.path.dirname(o), exist_ok=True)
    t = time.time()
    r = subprocess.run(['lean', src[m], '-o', o + '.tmp'], env=env, capture_output=True, text=True)
    text = r.stdout + r.stderr
    ok = r.returncode == 0 and 'declaration uses' not in text
    if ok:
        os.replace(o + '.tmp', o)
    return m, ok, text, time.time() - t

def check_one(m):
    t = time.time()
    r = subprocess.run(['leanchecker', m], env=env, capture_output=True, text=True)
    return m, r.returncode == 0, r.stdout + r.stderr, time.time() - t

def run(work, todo, need):
    done, count, total = set(src) - set(todo), 0, len(todo)
    todo, running = list(todo), {}
    with ThreadPoolExecutor(jobs) as pool:
        while todo or running:
            for m in [m for m in todo if all(d in done for d in need[m])]:
                if len(running) >= jobs:
                    break
                todo.remove(m)
                running[pool.submit(work, m)] = m
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in finished:
                del running[f]
                m, ok, text, sec = f.result()
                count += 1
                print('%3d/%d %-24s %s %4.0f s' % (count, total, m, 'ok' if ok else 'FAILED', sec), flush=True)
                for a in re.findall(r"'[^']+' depends on axioms: \[[^\]]*\]", text):
                    if re.search(r'final|erickson_sets|edges_not_four|cstar_eq|\.lim', a):
                        print('      ' + ' '.join(a.split()), flush=True)
                if not ok:
                    sys.exit(text)
                done.add(m)

if '--check' in sys.argv:
    run(check_one, list(src), {m: [] for m in src})
    print('All %d files passed the second run of the kernel.' % len(src))
else:
    run(compile_one, [m for m in src if not os.path.exists(olean(m))], deps)
    print('All %d files compiled, no error, no `sorry`.' % len(src))
