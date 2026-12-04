# merge7b.py -- P119/P120 (2026-12-04, Opus 5.5). Gap-1 two pairs: merge the case files of one level (parts of cover7b.py), re-check EVERY case
# with the chain (tables at labels Vt, solver sol; cube + FIX >= LEVEL in every model; target 2m - LEVEL, slope 4, from m = 4), check that the
# union covers every phi on F7 satisfying the T7 relations inside F7 with FIX >= LEVEL, greedily minimise, and check that every kept case is needed.
# Usage: python3 -I merge7b.py out.json LEVEL Vt solver case_files...
import sys, os, json, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chaingen as G
out, LEVEL, Vt, sol = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]; files = sys.argv[5:]; t0 = time.time()
U = (0, 1, 3, 4); sh = G.Shape(Vt, U)
def at(S): return tuple(sorted(((x % Vt) for x in S)))
cases = []; seen = set()
for fn in files:
    for c in json.load(open(fn))['cases']:
        key = json.dumps(c['cube'], sort_keys=True)
        if key in seen: continue
        seen.add(key); cases.append(([(tuple(f), s) for f, s in c['cube']], [tuple(t) for t in c['bits']]))
def ok(cube, bits):
    T = G.tables(sh, [at(t) for t in bits], cube=[(at(f), s) for f, s in cube], solver=sol, fixmin=LEVEL)
    return G.all_lengths(T, 4, lambda n: 2 * n - LEVEL, 4)
res = [ok(c, b) for c, b in cases]; nok = sum(r['ok'] for r in res)
def covered(cs):
    M = G.Model(sh, (), sh.fix_edges, sol, fixmin=LEVEL)
    for c, _ in cs: M.S.add_clause([-M.var(at(f)) * s for f, s in c])
    r = not M.S.solve(assumptions=M.base); M.close(); return r
good = [cb for cb, r in zip(cases, res) if r['ok']]
cov_all = covered(good)
rng = random.Random(0); idx = list(range(len(good))); rng.shuffle(idx); removed = set()
for i in idx:
    if covered([c for k, c in enumerate(good) if k not in removed and k != i]): removed.add(i)
kept = [c for k, c in enumerate(good) if k not in removed]
needed = all(not covered([c for k, c in enumerate(kept) if k != i]) for i in range(len(kept)))
R = {'LEVEL': LEVEL, 'Vt': Vt, 'solver': sol, 'files': files, 'cases_in': len(cases), 'cases_chain_ok': nok, 'k0': sorted(set(r.get('k0') for r in res if r['ok'])),
     'union_covers': cov_all, 'kept': len(kept), 'every_kept_case_needed': needed, 'covered_after_minimisation': covered(kept),
     'cube_sizes': sorted(len(c) for c, _ in kept), 'bits': sorted(len(b) for _, b in kept), 'sec': round(time.time() - t0, 1),
     'cases': [{'cube': [[list(f), s] for f, s in c], 'bits': [list(t) for t in b]} for c, b in kept]}
json.dump(R, open(out, 'w'), indent=0); print(json.dumps({k: v for k, v in R.items() if k != 'cases'}))
