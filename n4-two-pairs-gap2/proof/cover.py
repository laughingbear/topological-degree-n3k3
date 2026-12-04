# cover.py -- P112 (2026-12-04, Opus 5.5). Gap-2 two pairs U = (0,1,4,5), transfer family, ordering (0,1,4,5), fan side +1.
# Lemma C by a cover: find cubes c (sets of signs of the 70 fixed 4-sets of F8 = {V-1,0,...,6}) such that
#   (i)  every sign function on F8 with FIX >= 3 contains some cube (checked on the 8-point FIX model), and
#   (ii) for each cube, the max-plus chain with the cube and the hypothesis FIX >= 3 in every model gives ARC <= 2m - 1 for every odd m >= 3.
# Counterexample-guided: take an uncovered phi, check (ii) for the full phi, shrink greedily, block it, repeat. Then greedy-minimise the cover.
# Each case carries its own state bits: the 4 row bits plus extra triples added greedily when the row bits are too coarse (as in Theorem 14.1).
# Usage: python3 -I cover.py out.json V seed
import sys, os, json, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chain4 as C
out, V, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); z = 4; rng = random.Random(seed); bits = C.ROWS4; t0 = time.time()
def ok_case(cube, bits=bits):
    T = C.arc_tables(V, z, 2, bits, cube=cube, fixmin=3); r = C.all_lengths(T, 'odd', 1, n0=3); return r['ok'], r
def bound3(cube, bits):
    T = C.arc_tables(V, z, 2, bits, cube=cube, fixmin=3); v = T['L']
    for _ in range(2): v = C.mp_vm(v, T['W'])
    return C.mp_dot(v, T['R'])
def find_bits(cube, maxextra=3):
    b = list(C.ROWS4)
    for _ in range(maxextra + 1):
        ok, r = ok_case(cube, b)
        if ok: return b, r
        if len(b) == 4 + maxextra: return None, r
        b.append(min((t for t in C.TRIPLES if t not in b), key=lambda t: bound3(cube, b + [t])))
    return None, r
FX = C.fix_model(V, z); at3 = FX.atleast(3); cases = []; cbits = []; log = []
def block(cube): FX.S.add_clause([-l for l in FX.cube(cube)])
def save(status):
    json.dump({'status': status, 'V': V, 'z': z, 'seed': seed, 'bits': [list(b) for b in bits], 'seconds': round(time.time()-t0, 1),
               'cases': [{'cube': [[list(f), s] for f, s in c], 'bits': [list(t) for t in b]} for c, b in zip(cases, cbits)], 'log': log}, open(out, 'w'), indent=0)
while FX.S.solve(assumptions=at3):
    mdl = set(l for l in FX.S.get_model() if l > 0)
    phi = [(fo, 1 if FX.fvar(fo) in mdl else -1) for fo in C.FOURS]
    cb, r = find_bits(phi)
    if cb is None:
        log.append({'phi': [[list(f), s] for f, s in phi], 'chain': r}); save('FAIL'); print('FAIL', r, flush=True); sys.exit(1)
    cur = list(phi); order = list(range(len(cur))); rng.shuffle(order); drop = set()
    for i in order:
        trial = [c for k, c in enumerate(cur) if k not in drop and k != i]
        if ok_case(trial, cb)[0]: drop.add(i)
    cube = [c for k, c in enumerate(cur) if k not in drop]
    cases.append(cube); cbits.append(cb); block(cube)
    print('case', len(cases), 'size', len(cube), 'bits', len(cb), round(time.time()-t0, 1), flush=True); save('RUNNING')
print('cover found:', len(cases), 'cases', flush=True)
# greedy minimisation of the cover: drop a case if the others still cover FIX >= 3
def covered(cs):
    M = C.fix_model(V, z)
    for c in cs: M.S.add_clause([-l for l in M.cube(c)])
    r = not M.S.solve(assumptions=M.atleast(3)); M.close(); return r
keep = list(cases); idx = list(range(len(keep))); rng.shuffle(idx); removed = set()
for i in idx:
    trial = [c for k, c in enumerate(keep) if k not in removed and k != i]
    if covered(trial): removed.add(i)
cases = [c for k, c in enumerate(keep) if k not in removed]; cbits = [b for k, b in enumerate(cbits) if k not in removed]
assert covered(cases)
# control: dropping any kept case must break the cover
needed = all(not covered([c for k, c in enumerate(cases) if k != i]) for i in range(len(cases)))
log.append({'found': len(keep), 'kept': len(cases), 'every_kept_case_needed': needed}); save('OK'); print('OK kept', len(cases), 'of', len(keep), 'needed', needed, flush=True)
