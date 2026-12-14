
"""P417 task 3a/3b: which cells cut Phi on a path (chirotope).  All decisions by bb417 (exact, integers) with cell / variable filters;
every YES witness is re-verified in Python on the imposed cells.
usage: python cut417.py STARTS.json NAMEPREFIX LOG [nshuffle]"""
import sys, os, json, itertools, random, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'ref17'))
from core17 import *
HERE = os.path.dirname(os.path.abspath(__file__))   # core17 exports its own HERE
STARTS, PREF, LOGP = sys.argv[1], sys.argv[2], sys.argv[3]; NSH = int(sys.argv[4]) if len(sys.argv) > 4 else 30
out = open(LOGP, 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
P('# cmd: ' + ' '.join(sys.argv))
N = 10; TR = list(itertools.combinations(range(N), 3)); TMP = tempfile.mkdtemp()
def mask(S): return sum(1 << x for x in S)
def bbX(s, t, cells=None, vars_=None, C=None, allc=None, H=None, pos=None):
    """exists eta with X >= t under the given cells (list of 6-sets; None = all) and kept variables (None = all)?"""
    args = [os.path.join(HERE, 'bb417'), 'X', str(t), '2000000000']
    if cells is not None or vars_ is not None:
        cf = '-'
        if cells is not None:
            cf = os.path.join(TMP, 'c.txt'); open(cf, 'w').write(' '.join(str(mask(T)) for T in cells) + '\n')
        args.append(cf)
        if vars_ is not None:
            vf = os.path.join(TMP, 'v.txt'); open(vf, 'w').write(' '.join(str(mask(S)) for S in vars_) + '\n'); args.append(vf)
    r = subprocess.run(args, input='%d\n%s\n' % (N, s), capture_output=True, text=True); tk = r.stdout.split()
    if tk[0] == 'YES':
        eta = {S: (1 if c == '+' else -1) for S, c in zip(pos, tk[1])}
        use = allc if cells is None else {T: allc[T] for T in cells}
        for T, cyc in use.items():
            seq = [eta[S] for S in cyc if vars_ is None or S in vars_]
            assert changes(seq) <= 2 or len(seq) < 4, 'witness fails cell %s' % (T,)
        assert sum(H[S] * eta[S] for S in H) >= t
        return True, eta
    assert tk[0] == 'NO', r.stdout
    return False, None
def phi(s, U, **kw):
    t = U
    while True:
        ok, eta = bbX(s, t, **kw)
        if ok: return t, eta
        t -= 2
def describe(C, T, cyc, H):
    arcs = {S: (S[1], S[3]) for S in H}   # crossing 4-set (i-1,i,j-1,j) -> arcs (i,j)
    items = []
    for S in cyc:
        items.append(('%s%s' % (arcs[S], '+' if H[S] > 0 else '-')) if S in H else ('n' + ''.join(map(str, S))))
    return '%s shape %s, %d positive (%d crossing): %s' % (''.join(map(str, T)), shape(T), len(cyc), sum(S in H for S in cyc), ' '.join(items))
starts = [x for x in json.load(open(STARTS)) if x['name'].startswith(PREF)]
for st in starts:
    s = st['chi']; C = Chi(N, {t: (1 if s[q] == '+' else -1) for q, t in enumerate(TR)}); pos = sorted(C.positive()); H, arcs = crossing(C)
    allc = all_cells(C); U = len(H); kw = dict(C=C, allc=allc, H=H, pos=pos)
    P('\n=== %s: U %d, positive 4-sets %d (non-crossing %d), cells %d; crossing pairs (arcs i,j with iota): %s' % (st['name'], U, len(pos), len(pos) - U, len(allc),
       ' '.join('%s%s' % (a, '+' if H[S] > 0 else '-') for a, S in sorted(arcs.items()))))
    hc = [T for T, cyc in allc.items() if sum(S in H for S in cyc) >= 4]
    dom = [S for S in pos if any(S[q + 1] == S[q] + 1 for q in range(3))]
    pe = phi(s, U, **kw)[0]
    P('Phi: no cells %d | H-cells only (%d cells, crossing variables only) %d | H-cells with all their positive sets %d | Phi_dom (%d domino-containing positive sets, all cells, subsequence rule) %d | all cells, all variables (Phi_edge) %d'
      % (phi(s, U, cells=[], **kw)[0], len(hc), phi(s, U, cells=hc, vars_=list(H), **kw)[0], phi(s, U, cells=hc, **kw)[0], len(dom), phi(s, U, vars_=dom, **kw)[0], pe))
    by = {}
    for T, cyc in allc.items():
        nc = sum(S in H for S in cyc); by.setdefault(nc, []).append(T)
    P('cells by number of crossing pairs: %s' % {k: len(v) for k, v in sorted(by.items())})
    for lo in range(0, 5):
        fam = [T for T, cyc in allc.items() if sum(S in H for S in cyc) >= lo]
        P('   Phi with the cells holding >= %d crossing pairs (%d cells): %d' % (lo, len(fam), phi(s, U, cells=fam, **kw)[0]))
    for label, t in (('(A) cells that make eta = iota impossible (X >= U infeasible)', U), ('(B) cells that force X <= Phi_edge (X >= Phi_edge + 2 infeasible)', pe + 2)):
        if t > U: continue
        rng = random.Random(4170); best = None; sizes = {}; union = set(); inter = None
        for sh in range(NSH):
            order = sorted(allc); rng.shuffle(order); keep = list(order)
            for T in order:
                trial = [x for x in keep if x != T]
                if not bbX(s, t, cells=trial, **kw)[0]: keep = trial
            assert not bbX(s, t, cells=keep, **kw)[0]
            assert all(bbX(s, t, cells=[x for x in keep if x != T], **kw)[0] for T in keep)   # irredundant
            sizes[len(keep)] = sizes.get(len(keep), 0) + 1; union |= set(keep); inter = set(keep) if inter is None else inter & set(keep)
            if best is None or len(keep) < len(best): best = sorted(keep)
        P('%s: %d deletion-filter runs, sizes of the irredundant systems %s; union %d cells, common to all runs %d' % (label, NSH, dict(sorted(sizes.items())), len(union), len(inter)))
        P('   smallest system found (%d cells):' % len(best))
        for T in best: P('     ' + describe(C, T, allc[T], H))
        link = {}
        for T in best:
            for S in allc[T]:
                if S not in H: link.setdefault(S, []).append(T)
        P('   non-crossing positive sets shared by >= 2 of its cells: %s' % {''.join(map(str, S)): len(v) for S, v in sorted(link.items()) if len(v) >= 2})
        P('   cells of the system with <= 3 crossing pairs: %d of %d' % (sum(1 for T in best if sum(S in H for S in allc[T]) <= 3), len(best)))
        if inter: P('   cells common to all runs: %s' % ' | '.join(describe(C, T, allc[T], H) for T in sorted(inter)))
    # which sets of flips reach Phi_edge
    Hs = sorted(H); nfl = (U - pe) // 2; feas = []
    if nfl <= 3:
        for Fl in itertools.combinations(Hs, nfl):
            ff = os.path.join(TMP, 'f.txt'); open(ff, 'w').write(' '.join(str(mask(S)) for S in Fl) + '\n')
            r = subprocess.run([os.path.join(HERE, 'bb417'), 'X', str(U), '2000000000', '-', '-', ff], input='%d\n%s\n' % (N, s), capture_output=True, text=True); tk = r.stdout.split()
            if tk[0] == 'YES':
                eta = {S: (1 if ch == '+' else -1) for S, ch in zip(pos, tk[1])}
                assert all(changes([eta[S] for S in cyc]) <= 2 for cyc in allc.values()) and all(eta[S] == (-H[S] if S in Fl else H[S]) for S in Hs)
                feas.append(Fl)
            else: assert tk[0] == 'NO'
        P('flip sets of size %d (crossing pairs with eta = -iota) that are edge-rule feasible: %d of %d: %s' % (nfl, len(feas), sum(1 for _ in itertools.combinations(Hs, nfl)),
          ' ; '.join('{' + ','.join(str(arcs_) for arcs_ in sorted((S[1], S[3]) for S in Fl)) + '}' for Fl in feas[:40])))
