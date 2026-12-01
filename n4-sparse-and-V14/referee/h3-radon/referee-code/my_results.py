# Referee's reruns of R3, R4, R5 with the referee's own encoder (myenc.py), other solvers, and RUP proofs checked by
# the referee's own checker (rupcheck.cpp).   Usage:
#   python3 my_results.py pairs                      (R3)
#   python3 my_results.py triples V                  (R4;  also the (R)-only test of 3b-1 at any V)
#   python3 my_results.py H V h [mode] [K-offset]    (R5;  mode full|lean)
# Environment: SOLVER (default g4 = Glucose 4.1; cd19 = CaDiCaL 1.9.5; ...), PROOF=1 to write and check RUP proofs.
import sys, os, time, itertools, subprocess
from myenc import MyEnc, solve
SOLVER = os.environ.get('SOLVER', 'g4'); PROOF = os.environ.get('PROOF', '0') == '1'
HERE = os.path.dirname(os.path.abspath(__file__)); PD = os.path.join(HERE, 'proofs'); os.makedirs(PD, exist_ok=True)

def checkmodel(E, model):
    val = set(model); return all(any(l in val for l in c) for c in E.cl)

def run(V, U, K, gpsets=(), mixed=True, tag=''):
    E = MyEnc(V); E.radon()
    for six in gpsets: E.gp(six)
    E.demand(U, K, mixed=mixed)
    name = f'V{V}_U{"-".join(map(str, U))}_K{K}_{tag}'; pf = os.path.join(PD, name + '.drup') if PROOF else None
    t = time.time(); r, model = solve(E, SOLVER, proof=pf); t = time.time() - t
    if r: assert checkmodel(E, model); return 'SAT', t, ''
    note = ''
    if PROOF:
        cnf = os.path.join(PD, name + '.cnf'); E.dimacs(cnf)
        out = subprocess.run([os.path.join(HERE, 'rupcheck'), cnf, pf], capture_output=True, text=True).stdout
        note = ' proof ' + ('VERIFIED' if 's VERIFIED' in out else 'NOT VERIFIED: ' + out.strip().replace('\n', ' | '))
        note += f' ({os.path.getsize(pf)//1024} kB)'
        os.remove(cnf); os.remove(pf)
    return 'UNSAT', t, note

def canon(U, V):
    return min(tuple(sorted((s * (u - r)) % V for u in U)) for r in range(V) for s in (1, -1))
def classes(V, h):
    seen = {}
    for U in itertools.combinations(range(V), h): seen.setdefault(canon(U, V), U)
    return sorted(seen)
def near(U, V, rad): return sorted({(u + k) % V for u in U for k in range(-rad, rad + 1)})

if __name__ == '__main__':
    what = sys.argv[1]
    if what == 'pairs':
        for V in (7, 8, 9, 10):
            b = (V - 3) // 2
            for dist in range(1, V // 2 + 1):
                U = (0, dist); r = run(V, U, 2 * b, tag='R'); out = f'V={V} b={b} distance={dist}: K=2b (R) only: {r[0]}{r[2]}'
                if r[0] == 'SAT':
                    S = near(U, V, 2); r = run(V, U, 2 * b, itertools.combinations(S, 6), tag='loc2'); out += f' | +GP inside pair+-2 ({len(S)} pts): {r[0]}{r[2]}'
                    if r[0] == 'SAT':
                        r = run(V, U, 2 * b, itertools.combinations(range(V), 6), tag='all'); out += f' | +all GP: {r[0]}{r[2]}'
                print(out, flush=True)
    elif what == 'triples':
        V = int(sys.argv[2]); b = (V - 3) // 2; only = sys.argv[3] if len(sys.argv) > 3 else ''
        for U in classes(V, 3):
            gaps = tuple(sorted((U[1] - U[0], U[2] - U[1], V - U[2] + U[0]))); out = f'V={V} b={b} gaps={gaps} U={U}:'
            for K, nm in ((3 * b - 1, '3b-1'), (3 * b - 2, '3b-2')):
                r = run(V, U, K, tag='R'); out += f'  [{nm}] (R) only: {r[0]}{r[2]}'
                if only == 'Ronly': continue
                if r[0] == 'SAT':
                    for rad in (1, 2):
                        S = near(U, V, rad); r = run(V, U, K, itertools.combinations(S, 6), tag=f'loc{rad}'); out += f'; +GP dist<={rad} ({len(S)} pts): {r[0]}{r[2]}'
                        if r[0] == 'UNSAT': break
                    else:
                        r = run(V, U, K, itertools.combinations(range(V), 6), tag='all'); out += f'; +all GP: {r[0]}{r[2]}'
            print(out, flush=True)
    elif what == 'H':
        V = int(sys.argv[2]); h = int(sys.argv[3]); mode = sys.argv[4] if len(sys.argv) > 4 else 'full'; off = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        b = (V - 3) // 2; K = h * b - h * (h - 1) // 2 + off; cl = classes(V, h); res = {'SAT': 0, 'UNSAT': 0}; t0 = time.time(); allsix = list(itertools.combinations(range(V), 6))
        sl = os.environ.get('SLICE')          # e.g. SLICE=59:79 to run only those classes (resume)
        if sl: i0, i1 = map(int, sl.split(':')); cl = cl[i0:i1]
        for U in cl:
            r = run(V, U, K, allsix, mixed=(mode == 'full'), tag='H' + mode); res[r[0]] += 1
            print(f'  U={U}: {r[0]} ({r[1]:.1f} s){r[2]}', flush=True)
        print(f'V={V} b={b} h={h} solver={SOLVER} mode={mode}: "sum >= {K}" (f_b(h) = {K - off}) over {len(cl)} classes: {res}; total {time.time() - t0:.0f} s', flush=True)
