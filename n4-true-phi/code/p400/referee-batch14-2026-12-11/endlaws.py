"""Own implementation of the P394 end laws (definitions read from ends394.py / the P394 prereg; see the report for the text).
  iso B3: block with c = 3 and no shared port on its cycle; position K = (1,k), R = row 1 (t < k), C = column k (s > 1), I = other.
  runs: maximal window intervals joined by crossing singletons; e_R = min_mu sum_{s in R} (W_s + sl + su) - |R| (prices 0).
  sinks: B1 (w 1), B0 (w 2), runs with e_R != 0 (w = -e_R; negative = run demand);  net = sum w = n1 + 2 n0 - sum e_R.
  (L_iso): n3iso <= net + 2.
  D: rho(cell (s,t)) = 1 / 0 / 1/2 as s-1 <, >, = k-t; window W(s) sits at (s, s+1); run rho = mean over its windows.
     D_row = sum_sinks w rho + 1 - sum_iso rho;  D_col = sum_sinks w (1-rho) + 1 - sum_iso (1-rho).
  X: TR = columns t of R-type iso, SC = rows s of C-type iso, K = corner iso present.
     cross_R = {s = 1} u {t in TR} u ({t = k} if K);  cross_C = {t = k} u {s in SC} u ({s = 1} if K).
     a sink is in a cross if one of its cells is.  X_row = net(cross_R) + 1 - (nR + K)  (tested if nR + K >= 1); X_col mirror.
  L: L_row = sum over sinks of w [in row 1] (corner block: w/2) + 1 - (nR + K/2);  L_col mirror (runs: any window in the line).
"""
import itertools, collections
from fractions import Fraction as Fr
import ownlib as O

def runs_and_e(S, bt, wt):
    k = S.k
    cuts = [s for s in range(2, k) if O.Sset(2 * s - 1, 2 * s + 1) not in S.owners]   # singleton S(s) not crossing
    bounds = [1] + cuts + [k]
    runs = [list(range(bounds[i], bounds[i + 1])) for i in range(len(bounds) - 1)]
    es = []
    for ss in runs:
        best = None
        # boundary mu at a cut: try both values, the run value must not depend on them (checked)
        vals = set()
        for lo in ((0, 1) if ss[0] != 1 else (None,)):
            for hi in ((0, 1) if ss[-1] != k - 1 else (None,)):
                b2 = None
                for bits in itertools.product((0, 1), repeat=len(ss) - 1):
                    mu = dict(zip(ss[1:], bits))
                    if lo is not None: mu[ss[0]] = lo
                    if hi is not None: mu[ss[-1] + 1] = hi
                    tot = 0
                    for s in ss:
                        f = ('W', s)
                        sl = 1 if s == 1 else mu[s]; su = 1 if s == k - 1 else 1 - mu[s + 1]
                        tot += wt[S.key(f, frozenset(), sl, su)] + sl + su
                    b2 = tot if b2 is None else min(b2, tot)
                vals.add(b2)
        assert len(vals) == 1, ('run value depends on the cut mu', ss, vals)
        es.append(vals.pop() - len(ss))
    return runs, es

def rho(s, t, k):
    a, b = s - 1, k - t
    return Fr(1) if a < b else (Fr(0) if a > b else Fr(1, 2))

def laws(S, bt, wt):
    k = S.k
    runs, es = runs_and_e(S, bt, wt)
    iso = []; sinks = []; n = collections.Counter()
    for f in S.faces:
        if f[0] != 'B': continue
        s, t = f[1]; c = len(S.H[f]); n[c] += 1
        if c == 3 and not any(Q in S.shared for Q in S.ports[f].values()):
            pos = 'K' if (s, t) == (1, k) else ('R' if s == 1 else ('C' if t == k else 'I'))
            iso.append(dict(st=(s, t), pos=pos, sub='+'.join(sorted(S.ports[f])) or 'none'))
        if c == 1: sinks.append(dict(ty='B1', cells=[(s, t)], w=1))
        if c == 0: sinks.append(dict(ty='B0', cells=[(s, t)], w=2))
    for ss, e in zip(runs, es):
        if e != 0: sinks.append(dict(ty='R' if e < 0 else 'Rdem', cells=[(s, s + 1) for s in ss], w=-e))
    U = {3: 1, 1: -1, 0: -2, 2: 0, 4: 0}
    u0_formula = sum(U[c] * m for c, m in n.items()) + sum(es) - 1
    net = sum(x['w'] for x in sinks); n3iso = len(iso)
    out = dict(k=k, n3iso=n3iso, net=net, Liso=net + 2 - n3iso, U0_lemma1=u0_formula, iso=[(x['st'], x['pos'], x['sub']) for x in iso])
    # D
    def rcell(cells): return sum((rho(s, t, k) for s, t in cells), Fr(0)) / len(cells)
    lhs = sum((rho(*x['st'], k) for x in iso), Fr(0)); rhs = sum((x['w'] * rcell(x['cells']) for x in sinks), Fr(0))
    out['D_row'] = rhs + 1 - lhs; out['D_col'] = (net - rhs) + 1 - (n3iso - lhs)
    # X
    TR = {x['st'][1] for x in iso if x['pos'] == 'R'}; SC = {x['st'][0] for x in iso if x['pos'] == 'C'}
    K = any(x['pos'] == 'K' for x in iso); nR = sum(x['pos'] == 'R' for x in iso); nC = sum(x['pos'] == 'C' for x in iso)
    inR = lambda s, t: s == 1 or t in TR or (K and t == k)
    inC = lambda s, t: t == k or s in SC or (K and s == 1)
    out['X_row'] = (sum(x['w'] for x in sinks if any(inR(*q) for q in x['cells'])) + 1 - (nR + K)) if nR + K else None
    out['X_col'] = (sum(x['w'] for x in sinks if any(inC(*q) for q in x['cells'])) + 1 - (nC + K)) if nC + K else None
    out['nI'] = sum(x['pos'] == 'I' for x in iso)
    # L
    def wl(x, line):
        if x['ty'] in ('B1', 'B0'):
            s, t = x['cells'][0]
            if (s, t) == (1, k): return Fr(x['w'], 2)
            return Fr(x['w']) if ((s == 1) if line == 'row' else (t == k)) else Fr(0)
        return Fr(x['w']) if any(((q[0] == 1) if line == 'row' else (q[1] == k)) for q in x['cells']) else Fr(0)
    out['L_row'] = sum((wl(x, 'row') for x in sinks), Fr(0)) + 1 - (nR + Fr(K, 2))
    out['L_col'] = sum((wl(x, 'col') for x in sinks), Fr(0)) + 1 - (nC + Fr(K, 2))
    out['pos_count'] = dict(collections.Counter(x['pos'] for x in iso))
    out['sub_count'] = dict(collections.Counter((x['pos'], x['sub']) for x in iso))
    return out
