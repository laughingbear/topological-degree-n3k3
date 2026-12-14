"""gadall433.py (P433, T4): run gad433.py on every composition of M labels (runs >= 1), up to mirror image, and collect the minimal
table-only gadgets that are NOT a Lemma-G block or an R6 gadget.   python gadall433.py M maxsize cap_per_window OUTDIR"""
import sys, os, json, subprocess, itertools, time
M, maxsize, cap, OUTDIR = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
os.makedirs(OUTDIR, exist_ok=True); here = os.path.dirname(os.path.abspath(__file__))
def comps(m):
    if m == 0: yield (); return
    for a in range(1, m + 1):
        for r in comps(m - a): yield (a,) + r
R6 = [{(1,3),(1,4),(1,5),(2,5)}, {(1,3),(1,5),(2,4),(2,5)}, {(1,4),(1,5),(2,4),(3,5)}, {(1,4),(1,5),(2,5),(3,5)}, {(1,4),(1,5),(2,4),(2,5)}]
def induced(runs, sets):
    """support labels of the gadget, their run structure, and the pairs relabelled on the support"""
    run_of = [];
    for k, r in enumerate(runs): run_of += [k] * r
    V = sorted({x for S in sets for x in S}); new = {v: i for i, v in enumerate(V)}
    typ = []; cur = 1
    for a, b in zip(V, V[1:]):
        if b == a + 1 and run_of[a] == run_of[b]: cur += 1
        else: typ.append(cur); cur = 1
    typ.append(cur)
    return tuple(typ), sorted((new[S[1]], new[S[3]]) for S in sets)
seen = {}; t0 = time.time(); done = 0; incomplete = []
for runs in sorted(set(min(c, c[::-1]) for c in comps(M))):
    arcs = sum(r - 1 for r in runs)
    if arcs < 3: continue
    name = '-'.join(map(str, runs)); out = os.path.join(OUTDIR, 'gad_%s.json' % name)
    subprocess.run([sys.executable, os.path.join(here, 'gad433.py'), ','.join(map(str, runs)), str(maxsize), cap, out], stdout=subprocess.DEVNULL, check=True)
    res = json.load(open(out)); done += 1
    if not res['complete']: incomplete.append(name)
    for g in res['minimal_gadgets']:
        typ, prs = induced(runs, [tuple(S) for S in g['sets']])
        known = (typ == (6,) and set(prs) in R6) or (typ == (3, 3) and set(prs) == R6[4])
        if known: continue
        key = (typ, tuple(prs))
        if key not in seen: seen[key] = dict(support_type=list(typ), pairs_on_support=prs, size=len(prs), min_saving=g['min_saving'], windows=[])
        seen[key]['windows'].append(dict(window=name, pairs=g['pairs'], chirotopes=g['chirotopes'], min_saving=g['min_saving'], saving_hist=g['saving_hist']))
summ = dict(M=M, maxsize=maxsize, windows_run=done, incomplete=incomplete, new_minimal_gadgets=len(seen), sec=round(time.time() - t0, 1),
            gadgets=sorted(seen.values(), key=lambda g: (g['size'], g['support_type'])))
json.dump(summ, open(os.path.join(OUTDIR, 'summary_M%d.json' % M), 'w'))
print(json.dumps({k: v for k, v in summ.items() if k != 'gadgets'}))
for g in summ['gadgets']: print(json.dumps(dict(support_type=g['support_type'], pairs_on_support=g['pairs_on_support'], min_saving=g['min_saving'], n_windows=len(g['windows']), first_window=g['windows'][0])))
