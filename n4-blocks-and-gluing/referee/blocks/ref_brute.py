# ref_brute.py -- solver-free checks (attack points 1, 4, 5):
#  (a) sanity of my relation predicates on random real point configurations (affine points in R^3 -> rank-4 chirotope: (R) and GP must hold);
#  (b) enumerate ALL sign functions phi on the 4-subsets of F (B3: 2^5, B4: 2^15), keep those satisfying the T-relations inside F,
#      histogram of FIX  => FIX range, and which levels are empty;
#  (c) for every level: every admissible phi with FIX = f lies in some case's cube (cover), for the full case list AND for the kept list;
#      which kept cases are needed; all at two label sizes (V = 9/11 and V = 25) to test label independence.
# Usage: python3 -I ref_brute.py BUNDLE_DIR KEPT_B3.json KEPT_B4.json
import sys, os, json, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_core as C
bundle, keptB3, keptB4 = sys.argv[1:4]

def det(M):
    n = len(M)
    if n == 1: return M[0][0]
    return sum((-1) ** c * M[0][c] * det([r[:c] + r[c + 1:] for r in M[1:]]) for c in range(n))
def sanity():
    rng = random.Random(7); bad = 0; n = 0
    for trial in range(40):
        V = 9; pts = [[1] + [rng.randint(-50, 50) for _ in range(3)] for _ in range(V)]
        I = C.Inst(V, (0, 1, 2)); I.relations(range(V))
        chi = {}
        for k, v in I.ids.items():
            d = det([pts[i] for i in k]); chi[v] = 1 if d > 0 else -1
            if d == 0: break
        else:
            for terms, pred in I.preds:
                n += 1; bad += not pred(tuple(chi[v] * s for v, s in terms))
    return n, bad
print('predicate sanity on real configurations: relations checked, violated =', sanity(), flush=True)

def at(S, V): return tuple(sorted(x % V for x in S))
def enumerate_phi(V, U):
    I = C.Inst(V, U); F = C.fixed_block(V, U); I.relations(F)
    fours = [tuple(sorted(q)) for q in itertools.combinations(F, 4)]; vs = [I.bvar(q) for q in fours]
    # slots on edges inside F
    Fs = set(F); fix = []
    for u in U:
        for j in I.slot_edges(u):
            if j in Fs and (j + 1) % V in Fs: fix.append(I.slot_terms(u, j))
    out = []
    for bits in itertools.product((1, -1), repeat=len(vs)):
        val = dict(zip(vs, bits))
        if all(pred(tuple(val[v] * s for v, s in terms)) for terms, pred in I.preds):
            fixv = sum(C.Inst.slot_value(tuple(val[v] * s for v, s in t)) for t in fix)
            out.append((dict(zip(fours, bits)), fixv))
    return out, len(fix), len(I.preds), len(vs)
def in_cube(phi, cube, V): return all(phi[at(q, V)] == s for q, s in cube)

R = {}
for name, U, files, kept_file, Vs in (('B3', (0, 1, 2), ['res_c0_L%d.json' % f for f in (-2, -1, 0, 1, 2)], keptB3, (9, 25)),
                                      ('B4', (0, 1, 2, 3), ['b4_c0_L%d.json' % f for f in (-2, -1, 0, 1, 2)], keptB4, (11, 25))):
    full = {}
    for fn in files:
        d = json.load(open(os.path.join(bundle, 'cases', fn))); assert d['status'] == 'DONE' and not d['unresolved'] and d['counterexample'] is None
        full[d['LEVEL']] = [[(tuple(q), s) for q, s in c['cube']] for c in d['cases']]
    kept = {int(f): [[(tuple(q), s) for q, s in c['cube']] for c in cs] for f, cs in json.load(open(kept_file))['kept_cases'].items()}
    for V in Vs:
        phis, nfix, npred, nv = enumerate_phi(V, U); hist = {}
        for _, f in phis: hist[f] = hist.get(f, 0) + 1
        rec = {'V_labels': V, 'brackets': nv, 'assignments': 2 ** nv, 'relations_inside_F': npred, 'admissible_phi': len(phis), 'fix_slots': nfix, 'FIX_histogram': dict(sorted(hist.items()))}
        lev = {}
        for f in sorted(set(hist) | set(full) | set(kept)):
            P = [p for p, ff in phis if ff == f]; fc = full.get(f, []); kc = kept.get(f, [])
            unc_full = sum(1 for p in P if not any(in_cube(p, c, V) for c in fc)); unc_kept = sum(1 for p in P if not any(in_cube(p, c, V) for c in kc))
            needed = [any(in_cube(p, c, V) and not any(in_cube(p, c2, V) for k2, c2 in enumerate(kc) if k2 != k) for p in P) for k, c in enumerate(kc)]
            lev[f] = {'phi': len(P), 'cases_full': len(fc), 'uncovered_by_full': unc_full, 'cases_kept': len(kc), 'uncovered_by_kept': unc_kept, 'every_kept_case_needed': all(needed)}
        rec['levels'] = lev; R[f'{name}/V{V}'] = rec; print(name, json.dumps(rec), flush=True)
json.dump(R, open('logs/ref_brute.json', 'w'), indent=1)
