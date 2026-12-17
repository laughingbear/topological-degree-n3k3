# C3(b): check sampled leaves of the 3/2 certificate with the referee's own encoder (my9.py), own CaDiCaL + drat-trim builds.
# Per leaf: (main) violation CNF must be UNSAT, DRAT-verified;  (ctrl) the same leaf with P lowered by 1 ("some edge tight or
# violated"); if SAT, the model is decoded and re-checked from scratch (all 1260 GP relations, cube, classes, gain) and the
# edge must be exactly tight (Q*g - P + phiJ - phiK == 0).
# Usage: c3b_run.py SAMPLEFILE OUTJSONL
import sys, json, os, subprocess, time, itertools, hashlib
sys.path.insert(0, '/home/claude/review42/work/scripts')
import my9
W = '/home/claude/review42/work'
CAD = W + '/tools/cadical/build/cadical'; DT = W + '/tools/drat-trim/drat-trim'
lexS = list(itertools.combinations(range(9), 4))
def tr(l):  # project literal (lex numbering, read from the file format) -> own literal
    return (1 if l > 0 else -1) * my9.VID[lexS[abs(l) - 1]]

def solve(B, tag, drat):
    cnf = f'/tmp/c3b_{tag}.cnf'; prf = f'/tmp/c3b_{tag}.drat'
    my9.write_cnf(B, cnf)
    args = [CAD, '-q', cnf] + ([prf] if drat else [])
    r = subprocess.run(args, capture_output=True, text=True)
    res = {20: 'UNSAT', 10: 'SAT'}.get(r.returncode, f'rc{r.returncode}')
    ver = '-'; model = None
    if res == 'UNSAT' and drat:
        d = subprocess.run([DT, cnf, prf, '-t', '1400'], capture_output=True, text=True)
        ver = 'VERIFIED' if 's VERIFIED' in d.stdout else 'NOT-VERIFIED'
    if res == 'SAT':
        model = {}
        for line in r.stdout.splitlines():
            if line.startswith('v'):
                for t in line.split()[1:]:
                    t = int(t)
                    if t: model[abs(t)] = 1 if t > 0 else -1
    for p in (cnf, prf):
        if os.path.exists(p): os.remove(p)
    return res, ver, model

def cls(sig, FS, pt):
    return sum(1 << i for i, T in enumerate(FS) if my9.chi(sig, tuple(T) + (pt,)) == 1)

def main():
    sample, out = sys.argv[1], sys.argv[2]
    done = set()
    if os.path.exists(out):
        for l in open(out): done.add((json.loads(l)['file'], json.loads(l)['idx']))
    todo = [json.loads(l) for l in open(sample)]
    hdrs = {}
    fo = open(out, 'a')
    for it in todo:
        fn, idx = it['file'], it['idx']
        if (fn, idx) in done: continue
        if fn not in hdrs:
            with open(fn) as f: hdrs[fn] = json.loads(f.readline())
        hdr = hdrs[fn]; leaf = it['leaf']
        FS = hdr['FSLIST'][leaf.get('fs', 0)]; P, Q = hdr['P'], hdr['Q']
        cube = [tr(l) for l in leaf['cube']]; phi = {int(c): int(v) for c, v in leaf['phi']}
        t0 = time.time()
        B = my9.leaf_violation_cnf(cube, phi, FS, P, Q)
        res, ver, _ = solve(B, f'{os.getpid()}m', True)
        rec = dict(file=fn, idx=idx, depth=len(leaf['cube']), fs=leaf.get('fs', 0), nphi=len(phi), main=res, drat=ver,
                   t_main=round(time.time() - t0, 1))
        # control: P - 1
        B2 = my9.leaf_violation_cnf(cube, phi, FS, P - 1, Q)
        res2, _, model = solve(B2, f'{os.getpid()}c', False)
        rec['ctrl'] = res2
        if model is not None:
            sig = {v: model[v] for v in range(1, my9.NSIGN + 1)}
            gpbad = sum(1 for rel in my9.gp_relations() if not my9.gp_ok(sig, rel))
            cubeok = all(sig[abs(l)] == (1 if l > 0 else -1) for l in cube)
            g = my9.gain(sig); a = phi.get(cls(sig, FS, 7), 0); b = phi.get(cls(sig, FS, 8), 0)
            rec.update(ctrl_gp_violations=gpbad, ctrl_cube_ok=cubeok, ctrl_gain=g, ctrl_phiJ=a, ctrl_phiK=b,
                       ctrl_edge_value=Q * g - P + a - b)
        fo.write(json.dumps(rec) + '\n'); fo.flush()
        print(rec, flush=True)
if __name__ == "__main__": main()
