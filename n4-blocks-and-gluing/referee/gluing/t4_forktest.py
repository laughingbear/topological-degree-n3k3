# t4_forktest.py -- referee: behavioural test of the fork/pipe time cap of job024/cover024.py. The function find_bits_capped is taken VERBATIM from the
# bundle file (source lines between "import multiprocessing as _mp" and "def find_bits(cube_rel):") and run with stub find_bits functions.
import sys, os, time, signal, subprocess, json
src = open(os.path.join(sys.argv[1], 'job024', 'cover024.py')).read()
a = src.index('import multiprocessing as _mp'); b = src.index('def find_bits(cube_rel):'); code = src[a:b]
def run(stub, tcap, label):
    ns = {'os': os, 'find_bits': stub}; os.environ['TCAP024'] = str(tcap); exec(code, ns)
    t0 = time.time()
    try: r = ('returned', ns['find_bits_capped']('X'))
    except BaseException as e: r = ('raised', type(e).__name__ + ': ' + str(e)[:80])
    dt = round(time.time() - t0, 2)
    try: os.waitpid(-1, os.WNOHANG); zombies = 'child left unreaped'
    except ChildProcessError: zombies = 'no child left'
    print(json.dumps({'case': label, 'result': r, 'sec': dt, 'children': zombies}), flush=True)
def s_ok(c): return [(-1, 0, 1)]
def s_none(c): return None
def s_slow(c): time.sleep(30); return ['late']
def s_exc(c): raise ValueError('boom')
def s_kill(c): os.kill(os.getpid(), signal.SIGKILL)
def s_segv(c): os.kill(os.getpid(), signal.SIGSEGV)
def s_exit(c): sys.exit(7)                 # SystemExit is a BaseException -> caught, sent as 'err'
def s_big(c): return [tuple(range(3))] * 200000     # several MB: larger than the pipe buffer, parent must drain it
def s_unpicklable(c): return lambda: 0
def s_stdout(c): print('child prints'); return ['ok']
def s_mem(c):
    x = []
    while True: x.append(bytearray(50_000_000))    # MemoryError or OOM kill
run(s_ok, 5, 'normal result'); run(s_none, 5, 'find_bits returns None'); run(s_slow, 1, 'timeout (cap 1 s, child sleeps 30 s)')
run(s_exc, 5, 'child raises'); run(s_kill, 5, 'child SIGKILLed (e.g. OOM killer)'); run(s_segv, 5, 'child segfaults'); run(s_exit, 5, 'child calls sys.exit')
run(s_big, 20, 'result larger than the pipe buffer'); run(s_unpicklable, 5, 'unpicklable result'); run(s_stdout, 5, 'child prints to stdout'); run(s_ok, 0, 'TCAP = 0 (no fork)')
# race: child finishes at (almost) exactly the cap
def s_edge(c): time.sleep(1.0); return ['edge']
for i in range(5): run(s_edge, 1.0, f'race: child done at the cap #{i}')
# orphan: parent killed while waiting -> does the child keep running?
helper = '''
import os, sys, time
src = open(sys.argv[1]).read(); a = src.index('import multiprocessing as _mp'); b = src.index('def find_bits(cube_rel):')
def find_bits(c):
    open(sys.argv[2], 'w').write(str(os.getpid())); time.sleep(600)
os.environ['TCAP024'] = '300'; ns = {'os': os, 'find_bits': find_bits}; exec(src[a:b], ns); ns['find_bits_capped']('X')
'''
pf = '/tmp/_child_pid'; 
if os.path.exists(pf): os.remove(pf)
p = subprocess.Popen([sys.executable, '-c', helper, os.path.join(sys.argv[1], 'job024', 'cover024.py'), pf]); time.sleep(1.5); p.terminate(); p.wait(); time.sleep(0.5)
cpid = int(open(pf).read())
try: os.kill(cpid, 0); alive = True; os.kill(cpid, 9)
except ProcessLookupError: alive = False
print(json.dumps({'case': 'parent terminated (SIGTERM) while a capped search runs', 'child_still_running_as_orphan': alive}))
