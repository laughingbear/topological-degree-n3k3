"""Item 3 (OWN): the two (V1) witnesses.
For each witness path: own chirotope, positive 4-sets, crossing pairs, cells; the stored edge-rule eta checked on EVERY cell; X(eta);
every D_l against c_n (and D2_l); own MILP for D1 = max over edge-rule eta of min_l D_l.  Over OM liftings: own 5-set tables (sector
method), the stored N = 10 OM witness checked on all 252 tables, its D_l, and own max-min MILP (pattern-selection formulation) for
both paths.  Realisability of each witness by real heights: exact (LP point rechecked in Fractions, or a Gordan certificate verified
in Fractions), for the whole pattern and for the part that enters X and the D_l.
usage: python3 item3_v1.py RUN_DIR LOG"""
import sys, os, json, ast, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
from milp17 import max_min_linear
from realise17 import realisable, dep_vec, cramer
from om17 import all_tables, check_om, om_milp
RUN = sys.argv[1]; out = open(sys.argv[2], 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
def cn(n): return (n - 1) // 2
def keyS(k): return tuple(int(x) for x in k.split(','))

def forms(chi, which):
    N = chi.N; full = list(range(N)); H, _ = crossing(chi)
    Fs = []
    rng = range(N) if which == 1 else range(N - 1)
    for l in rng:
        vs = full[:l] + full[l + which:]
        Hm, _ = crossing(chi, vs); D = dict(H)
        for S, io in Hm.items(): D[S] = D.get(S, 0) - io
        Fs.append({S: v for S, v in D.items() if v != 0})
    return Fs

def evalD(Fs, eta): return [sum(v * eta[S] for S, v in D.items()) for D in Fs]

wit = [('N9 (climb s4122 [11])', 'p412/out/del412_climb_N9_s4122.json', 11),
       ('N10 (climbfromD2 s4142 [last])', 'p412/out/del412_climbfromD2_p408_s4142.json', -1)]
omw = {1: 'p412/out/omdel412_N10a.json'}
for wi, (name, f, idx) in enumerate(wit):
    d = json.load(open(os.path.join(RUN, f)))[idx]
    G = parse_g(d['g']); N = len(G); n = N - 1; chi = Chi.from_G(G); pos = chi.positive(); H, arcs = crossing(chi)
    cells = all_cells(chi)
    eta = {keyS(k): v for k, v in (d['D1_eta'] if isinstance(d['D1_eta'], dict) else ast.literal_eval(d['D1_eta'])).items()}
    P('== %s: N %d, n %d arcs, %d positive 4-sets (stored eta has %d keys; same set: %s), U %d, %d cells'
      % (name, N, n, len(pos), len(eta), set(eta) == set(pos), len(H), len(cells)))
    mx = max(changes([eta[S] for S in c]) for c in cells.values())
    P('   edge rule: max sign changes over all %d cells = %d -> %s' % (len(cells), mx, 'OK' if mx <= 2 else 'VIOLATED'))
    X = sum(H[S] * eta[S] for S in H); P('   X(eta) = %d   (B(n) = %d)' % (X, sum(cn(j) for j in range(3, n + 1))))
    F1 = forms(chi, 1); F2 = forms(chi, 2)
    D1 = evalD(F1, eta); D2 = evalD(F2, eta)
    P('   D_l, l = 0..%d: %s   min %d vs c_n = %d -> %s' % (n, D1, min(D1), cn(n), 'V1 VIOLATED' if min(D1) > cn(n) else 'no violation'))
    P('   D2_l: %s   min %d vs n - 2 = %d' % (D2, min(D2), n - 2))
    pairs = sorted((a, (H[S], eta[S])) for a, S in arcs.items())
    P('   crossing pairs (i,j): iota, eta = %s' % ' '.join('(%d,%d):%+d,%+d' % (a[0], a[1], b[0], b[1]) for a, b in pairs))
    v, e2, st, db = max_min_linear(sorted(pos), list(cells.values()), F1, tlim=300)
    P('   own MILP: D1 = max over edge-rule eta of min_l D_l = %s (status %d, dual bound %s); integer recheck of its witness: %s'
      % (round(v), st, db, (all(changes([e2[S] for S in c]) <= 2 for c in cells.values()), min(evalD(F1, e2)))))
    # realisability of the witness
    used = set(H)
    for D in F1: used |= set(D)
    for sub, lab in ((eta, 'whole pattern (%d positive 4-sets)' % len(eta)), ({S: eta[S] for S in used}, 'only the 4-sets in X and the D_l (%d)' % len(used))):
        st_, w = realisable(G, sub)
        if st_ == 'no':
            P('   height realisability of the %s: NO - Gordan certificate with %d nonzero weights, verified exactly: sum y_S eta_S alpha_S = 0, y >= 0'
              % (lab, len(w)))
            P('      certificate: %s' % {','.join(map(str, S)): str(y) for S, y in sorted(w.items())})
        else:
            P('   height realisability of the %s: %s' % (lab, st_))
    # OM liftings
    tabs = all_tables(G)
    npat = set(len(p) for c, p in tabs.values())
    P('   own 5-set tables: %d five-sets, patterns per table %s' % (len(tabs), npat))
    circ = list(itertools.combinations(range(N), 4))
    # OM max-min: forms in sigma (Cramer convention): eta_S = sg_S sigma_S on positive S
    sg = {S: (1 if cramer(G, S)[0] > 0 else -1) for S in pos}
    F1s = [{S: v * sg[S] for S, v in D.items()} for D in F1]
    vom, sig, stom, dbom = om_milp(N, tabs, forms=F1s, tlim=600)
    etaom = {S: sg[S] * sig[S] for S in pos}
    P('   own OM MILP: max over OM liftings of min_l D_l = %s (status %d, dual bound %s); witness: tables violated %d, edge rule max changes %d, D_l %s'
      % (round(vom), stom, dbom, check_om(tabs, sig), max(changes([etaom[S] for S in c]) for c in cells.values()), evalD(F1, etaom)))
    if wi in omw:
        od = json.load(open(os.path.join(RUN, omw[wi])))[0]
        sraw = od['D1om_sigma'] if isinstance(od['D1om_sigma'], dict) else ast.literal_eval(od['D1om_sigma'])
        sgm = {keyS(k): v for k, v in sraw.items()}
        e3 = {S: sg[S] * sgm[S] for S in pos}
        P('   stored OM witness (omdel412_N10a.json, D1om_sigma; Cramer convention): %d circuits; 5-set tables violated: %d of %d; edge rule max changes %d; X %d; D_l %s, min %d vs c_n %d'
          % (len(sgm), check_om(tabs, sgm), len(tabs), max(changes([e3[S] for S in c]) for c in cells.values()),
             sum(H[S] * e3[S] for S in H), evalD(F1, e3), min(evalD(F1, e3)), cn(n)))
        vecs = {S: cramer(G, S) for S in sgm}
        st_, w = realisable(G, sgm, vecs)
        P('   height realisability of the stored OM witness (all %d circuits): %s%s' % (len(sgm), st_, (' (certificate with %d weights, verified exactly)' % len(w)) if st_ == 'no' else ''))
        sub = {S: sgm[S] for S in used}
        st_, w = realisable(G, sub, {S: cramer(G, S) for S in sub})
        P('   ... restricted to the 4-sets in X and the D_l: %s%s' % (st_, (' (certificate with %d weights)' % len(w)) if st_ == 'no' else ''))
