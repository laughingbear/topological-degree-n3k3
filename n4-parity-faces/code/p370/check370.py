"""P370 self-check (exact; referee reflib8 primitives only: crossing tests, iota, path-built face cycles).
Checks, separately:
 (G) gap-2 diagonal rule: if (i,i+2) and (i+1,i+3) both cross then iota(i+1,i+3) = -iota(i,i+2)          [every state, every i]
 (A) window alternation: any two crossing window H-pairs whose edges share a vertex have opposite iota       [every window]
 (F) first-edge signs at a BW edge: X: iota(a,j) = -D (j = a+3, a+4), iota(a+2,a+4) = -D, D = sgn det(g_{a+2},g_{a+3},g_{a+4});
     Y: iota(i,a+4) = D (i = a, a+1), iota(a,a+2) = D, D = sgn det(g_{a-1},g_a,g_{a+1})                  [every BW edge]
 (B) block side (P368): normalised shared coefficient = -D (X) / +D (Y)                                     [every BW edge]
 (W) Theorem W: if on the window cycle S is followed (one direction) by window H-edges e1, e2 and later by an adjacent pair of window
     H-edges (or e3 is a window H-edge), the certificate S, e1, e2, C exists: predicted signs hold, shared coefficients cancel, and
     eps_B rel_B + eps_W rel_W = sum of iota*eta over the six H-facets (exact coefficient comparison).
 Also: coverage of Theorem W's hypothesis among BW edges by delta (inputs with delta: bw369 outputs).
usage: python3 check370.py OUT.log FILE [FILE ...]      (FILE: bw369 output json with delta, or json with 'states'/'tight'/list of {'g':...})
       python3 check370.py OUT.log --random N RANGE SEED   (random N = 8 configurations meeting the BW hypotheses)
       add --neg to flip a predicted sign (negative control: must fail)"""
import sys, os, json, random, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R

NEG = '--neg' in sys.argv
args = [x for x in sys.argv[1:] if x != '--neg']
tal = collections.Counter(); fails = []

def tile_pairs(s, t):
    return [(2*s-1, 2*t), (2*s-1, 2*t+1), (2*s, 2*t), (2*s, 2*t+1)]

def wpairs(a):
    return {'Sl': (a, a+2), 'a3': (a, a+3), 'a4': (a, a+4), 'b3': (a+1, a+3), 'b4': (a+1, a+4), 'Su': (a+2, a+4)}

def edge_of(T, p):
    i, j = p
    return frozenset(set(T) - {i-1, i, j-1, j})

def fail(tag, info):
    tal['FAIL ' + tag] += 1
    if len(fails) < 20:
        fails.append('%s %s' % (tag, info))

def check_state(g, delta_by_edge=None):
    N = len(g); k = (N - 2) // 2
    cp = R.crossing_pairs(g)
    io = {p: R.iota(g, *p) for p in cp}
    # (G)
    for i in range(1, N - 3):
        p, q = (i, i + 2), (i + 1, i + 3)
        if q[1] <= N - 1 and p in cp and q in cp:
            tal['G checks'] += 1
            if io[q] != -io[p]:
                fail('G', (i,))
    # (A) all windows
    for sp in range(1, k):
        a = 2*sp - 1; T = R.T_of(a, a + 3); W = wpairs(a)
        cr = [nm for nm, p in W.items() if p in cp]
        for x in cr:
            for y in cr:
                if x < y and edge_of(T, W[x]) & edge_of(T, W[y]):
                    tal['A checks'] += 1
                    if io[W[x]] != -io[W[y]]:
                        fail('A', (sp, x, y))
    # BW edges
    for s in range(1, k - 1):
        if sum(p in cp for p in tile_pairs(s, s + 2)) != 3:
            continue
        for kind in ('X', 'Y'):
            if kind == 'X':
                sp = s + 1; Q = (2*s, 2*s + 3, 2*s + 4, 2*s + 5)
            else:
                sp = s; Q = (2*s - 2, 2*s - 1, 2*s, 2*s + 3)
            if not R.crossing(g, Q):
                continue
            a = 2*sp - 1; Qm = R.mask(Q); W = wpairs(a)
            tal['BW edges'] += 1
            if kind == 'X':
                D = R.sgn(R.det3(g[a + 2], g[a + 3], g[a + 4]))
                pred = {'a3': -D, 'a4': -D, 'Su': -D}; bpred = -D
            else:
                D = R.sgn(R.det3(g[a - 1], g[a], g[a + 1]))
                pred = {'a4': D, 'b4': D, 'Sl': D}; bpred = D
            if NEG:
                pred = {x: -v for x, v in pred.items()}
            # (F)
            for nm, v in pred.items():
                if W[nm] in cp:
                    tal['F checks'] += 1
                    if io[W[nm]] != v:
                        fail('F', (kind, s, nm))
            # (B) block side from its own cycle
            TB = R.T_of(2*s - 1, 2*s + 4)
            cycB = [R.Qmask_of_edge(TB, e) for e in R.cycle_from_path(g, TB)]
            HB = {R.S(*p): io[p] for p in tile_pairs(s, s + 2) if p in cp}
            fourB = [m for m in cycB if m in HB or m == Qm]
            coefB = {m: (-1) ** i for i, m in enumerate(fourB)}
            ratB = {coefB[m] * HB[m] for m in HB}
            if len(fourB) != 4 or len(ratB) != 1:
                fail('B shape', (kind, s)); continue
            epsB = ratB.pop(); nB = epsB * coefB[Qm]
            tal['B checks'] += 1
            if nB != bpred:
                fail('B', (kind, s))
            # (W)
            TW = R.T_of(a, a + 3)
            cycW = [R.Qmask_of_edge(TW, e) for e in R.cycle_from_path(g, TW)]
            HW = {R.S(*p): io[p] for nm, p in W.items() if p in cp}
            n = len(cycW); iS = cycW.index(Qm)
            hyp = False; done = False
            for d in (1, -1):
                seq = [cycW[(iS + d * q) % n] for q in range(1, n)]
                if len(seq) < 3 or seq[0] not in HW or seq[1] not in HW:
                    continue
                cands = []
                if seq[2] in HW:
                    cands.append(seq[2])
                for q in range(2, len(seq) - 1):
                    if seq[q] in HW and seq[q + 1] in HW:
                        cands += [seq[q], seq[q + 1]]
                if not cands:
                    continue
                hyp = True
                A, B = seq[0], seq[1]
                good = [C for C in cands if HW[C] == HW[A]]
                if HW[B] != -HW[A] or not good:
                    fail('W signs', (kind, s)); done = True; break
                C = good[0]
                four = [m for m in seq if m in (A, B, C)]
                coefW = {Qm: 1}
                for i, m in enumerate(four):
                    coefW[m] = (-1) ** (i + 1)
                ratW = {coefW[m] * HW[m] for m in (A, B, C)}
                if len(ratW) != 1:
                    fail('W ratio', (kind, s)); done = True; break
                epsW = ratW.pop(); nW = epsW * coefW[Qm]
                if nW != -nB:
                    fail('W cancel', (kind, s)); done = True; break
                tot = collections.Counter()
                for m in fourB:
                    tot[m] += epsB * coefB[m]
                for m in (Qm, A, B, C):
                    tot[m] += epsW * coefW[m]
                target = {m: HB[m] for m in HB}
                target.update({m: HW[m] for m in (A, B, C)})
                if any(tot[m] != target.get(m, 0) for m in set(tot) | set(target)):
                    fail('W identity', (kind, s)); done = True; break
                tal['W certificates ok'] += 1; done = True; break
            dl = None if delta_by_edge is None else delta_by_edge.get((kind, s))
            tal['BW %s delta=%s W-hypothesis=%s' % (kind, dl, hyp)] += 1

def load(fn):
    D = json.load(open(fn))
    if isinstance(D, dict):
        D = D.get('states') or D.get('tight') or []
    return D

out = args[0]
if args[1] == '--random':
    nN, Rg, seed = int(args[2]), int(args[3]), int(args[4])
    rng = random.Random(seed); got = 0; tried = 0
    while got < nN and tried < 400 * nN:
        tried += 1
        g = [tuple(rng.randint(-Rg, Rg) for _ in range(3)) for _ in range(8)]
        if not R.generic(g):
            continue
        cp = R.crossing_pairs(g)
        if sum(p in cp for p in tile_pairs(1, 3)) != 3:
            continue
        if not (R.crossing(g, (2, 5, 6, 7)) or R.crossing(g, (0, 1, 2, 5))):
            continue
        got += 1
        check_state(g)
    tal['random configs'] = got
else:
    seen = set()
    for fn in args[1:]:
        for r in load(fn):
            key = json.dumps(r['g'])
            if key in seen:
                continue
            seen.add(key)
            g = [tuple(Fr(x) for x in v) for v in r['g']]
            dmap = {(e['kind'], e['s']): e['delta'] for e in r.get('bw', [])} if 'bw' in r else None
            check_state(g, dmap)
    tal['states'] = len(seen)
with open(out, 'w') as fh:
    fh.write('neg=%s %s\n' % (NEG, dict(sorted(tal.items()))))
    fh.write('\n'.join(fails) + '\n')
print(open(out).read()[:4000])
