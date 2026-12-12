"""verify30.py -- reruns the exact checks behind the thirtieth addendum (n4-parity-faces). Python 3 + numpy; about a minute.
Run from this folder:  python3 verify30.py
  1. Lemmas 30.3a-d and the groups of Theorem 30.4 on Z_k, k = 3..16 (code/p364/check_partA.py; integers only).
  2. Theorem 30.2: the 241 weight-1 window/end-block certificates at V = 9 (code/p360/check_cert.py on cert_V9_Fstar.json).
  3. Theorem 30.6: the 241 weight-1 parity-face certificates at V = 9 (same checker on cert_V9_par.json).
  4. Theorem 30.8, k = 6..12: the integral primal solutions on Z_k beat k^2 (code/p361/check_z.py; exact Gale complex, no libraries).
  5. Theorem 30.18: the mixed-propagation table (198 crossing patterns, product forced in 114: 57 at +1, 57 at -1).
"""
import os, sys, json, glob, subprocess
H = os.path.dirname(os.path.abspath(__file__)); C = os.path.join(H, 'code'); PY = sys.executable; ok = True

def run(args, cwd):
    r = subprocess.run([PY] + args, cwd=cwd, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr

def report(name, cond, detail=''):
    global ok
    ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + name + (('  ' + detail) if detail else ''), flush=True)

rc, out = run(['check_partA.py', '16'], os.path.join(C, 'p364'))
report('1 Z_k lemmas and groups, k <= 16', rc == 0 and out.strip().endswith('failures 0'), out.strip().splitlines()[-1])

for name, f in (('2 Theorem 30.2 certificates (windows + end block)', 'out/cert_V9_Fstar.json'),
                ('3 Theorem 30.6 certificates (parity faces)', '../p364/out/cert_V9_par.json')):
    rc, out = run(['check_cert.py', '8', '8', f], os.path.join(C, 'p360'))
    line = out.strip().splitlines()[-1] if out.strip() else ''
    report(name, rc == 0 and 'certificates 241 distinct complexes 241 problems {}' in line and 'max exact cost 8' in line, line[:120])

files = sorted(glob.glob(os.path.join(C, 'p361', 'out', 'Zprimal_N*.json')), key=lambda p: int(p.split('_N')[1].split('.')[0]))
rc, out = run(['check_z.py'] + [os.path.relpath(f, os.path.join(C, 'p361')) for f in files], os.path.join(C, 'p361'))
objs = [l.split('=')[1].split('>')[0].strip() for l in out.splitlines() if '|objective|' in l]
allchecks = out.count("False") == 0 and out.count('> k^2') == len(files)
report('4 Theorem 30.8, F* LP > k^2 on Z_k, N = 14..26', rc == 0 and allchecks and objs == ['37', '55', '77', '103', '133', '167', '205'],
       'objectives ' + ', '.join(objs))

tab = json.load(open(os.path.join(C, 'p371', 'chirotable371.json')))
forced = [v[0] for v in tab.values() if len(v) == 1]
report('5 mixed-propagation table', len(tab) == 198 and len(forced) == 114 and forced.count(1) == 57 and forced.count(-1) == 57,
       '%d patterns, %d forced (+1: %d, -1: %d)' % (len(tab), len(forced), forced.count(1), forced.count(-1)))

print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED'); sys.exit(0 if ok else 1)
