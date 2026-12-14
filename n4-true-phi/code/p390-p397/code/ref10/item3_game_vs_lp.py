"""Item 3/4 (OWN): the true parity LP, the grid game from own abstract data + own exact tables (solved exactly by a row-by-row
dynamic programme, cross-checked by brute force for k <= 4), and Proposition R tested three ways:
  (R1) game >= LP - k^2 on every state (a violation would REFUTE Proposition R);
  (R2) for random 0/1 label vectors: the split LP built from the actual cycles (HiGHS, global LP with split copies) equals
       k^2 + sum of table costs for those labels (checks that each face's local LP is what its key encodes, on real data);
  (R3) comparison with the authors' shipped game values where available.
usage: python3 item3_game_vs_lp.py LOGDIR OUT.json SET=FILE[,FILE..] [SET=...] [--every SET=n] [--split n]
  SET names: stored, walks, tight, chiro ; --split n = number of random label vectors per state for (R2) (default 3)"""
import sys, os, json, itertools, collections, random, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import rlib10 as L

# ----------------------------------------------------------------------------- tables (own, from item2)
def load_tables(logdir):
    bt = {}; wt = {}
    for k, v in json.load(open(os.path.join(logdir, 'own_block_table.json'))):
        bt[(k[0], frozenset(k[1]), frozenset(k[2]))] = Fr(v)
    for k, v in json.load(open(os.path.join(logdir, 'own_window_table.json'))):
        wt[(frozenset(k[0]), frozenset(k[1]), frozenset(k[2]), frozenset(k[3]), k[4], k[5])] = Fr(v)
    return bt, wt

# ----------------------------------------------------------------------------- state -> structure
def build(chi):
    N = chi.N; k = (N - 2) // 2
    assert N == 2 * k + 2
    faces = L.windows(k) + L.blocks(k)
    pairs = [(i, j) for i in range(1, N) for j in range(i + 2, N)]
    H = {}
    for (i, j) in pairs:
        if L.crossing(chi, L.Sset(i, j)):
            H[L.Sset(i, j)] = -chi(i, j - 1, j)
    cyc = {}; fdata = {}
    for f in faces:
        T = L.T_of(*f)
        chi6 = chi.restrict(T)
        kind = L.face_name(f)[0]
        d = L.face_data6(chi6, kind)
        fdata[f] = d
        cyc[f] = [frozenset(T[x] for x in range(6) if x not in e) for e in d['cycle']]
        # consistency: H edges on the face = crossing pairs inside T, with the same iota
        for e, (nm, io) in d['H'].items():
            Q = frozenset(T[x] for x in range(6) if x not in e)
            assert Q in H and H[Q] == io, ('iota mismatch', f, e)
    owners = collections.defaultdict(list)
    for f in faces:
        for Q in cyc[f]:
            owners[Q].append(f)
    covered = set(owners)
    assert all(Q in covered for Q in H), 'an H-facet lies on no parity face cycle'
    return dict(N=N, k=k, faces=faces, H=H, cyc=cyc, fd=fdata, owners=owners)

def parity_lp(G, split=None):
    """max sum_H iota eta over eta in [-1,1], 4-term relations of every parity face cycle.
    split = None: the coupled parity LP.  split = (tau, mu): every shared X/Y facet is split into one copy per face with weight
    -tau D (lower) / +tau D (upper); every singleton is split with weights iota*(1-mu_s) on W(s-1), iota*mu_s on W(s)."""
    keys = {}; obj = collections.defaultdict(float); rows = []
    k = G['k']
    def var(Q, f):
        kk = (Q, f) if (split is not None and len(G['owners'][Q]) == 2) else Q
        return keys.setdefault(kk, len(keys))
    for f in G['faces']:
        cy = G['cyc'][f]
        if not cy:
            continue
        T = L.T_of(*f)
        ix = [var(Q, f) for Q in cy]
        for sub in itertools.combinations(range(len(cy)), 4):
            rows.append([(ix[s], (-1) ** p) for p, s in enumerate(sub)])
        for Q in cy:
            if split is None:
                if Q in G['H']:
                    obj[var(Q, f)] = G['H'][Q]
                continue
            tau, mu = split
            if Q in G['H']:
                w = G['H'][Q]
                if len(G['owners'][Q]) == 2:           # an interior singleton
                    s_ = [s for s in range(1, k + 1) if L.Sset(2*s - 1, 2*s + 1) == Q][0]
                    f_is_Ws = (f == (2*s_ - 1, 2*s_ + 2))
                    w = w * (mu[s_] if f_is_Ws else 1 - mu[s_])
                obj[var(Q, f)] += w
            elif len(G['owners'][Q]) == 2 and tau.get(Q, 0):
                f1, f2 = G['owners'][Q]
                kd, D, lower = xy_info(G, Q)
                obj[var(Q, f)] += -tau[Q] * D if f == lower else tau[Q] * D
    n = len(keys)
    c = np.zeros(n)
    for j, w in obj.items():
        c[j] = -w
    rr, cc, vv = [], [], []
    for r, row in enumerate(rows):
        for j, sgn_ in row:
            rr += [2 * r, 2 * r + 1]; cc += [j, j]; vv += [sgn_, -sgn_]
    A = coo_matrix((vv, (rr, cc)), shape=(2 * len(rows), n)).tocsr()
    res = linprog(c, A_ub=A, b_ub=2 * np.ones(2 * len(rows)), bounds=[(-1, 1)] * n, method='highs')
    assert res.status == 0
    return -res.fun

def xy_info(G, Q):
    """kind, D_Q (chi of the shared triangle), lower face of a shared X/Y facet; derived from the X/Y set definitions"""
    k = G['k']
    for s in range(0, k + 1):
        for t in range(s + 2, k + 1):
            if Q == L.X_set(s, t):
                b = 2 * t
                return 'X', G['chi'](b - 1, b, b + 1), (2 * s - 1, 2 * t)
    for s in range(1, k + 1):
        for t in range(s + 1, k + 1):
            if Q == L.Y_set(s, t):
                a = 2 * s - 1
                low = (a, 2 * t) if t >= s + 2 else (a, a + 3)
                return 'Y', G['chi'](a - 1, a, a + 1), low
    raise ValueError('not an X/Y set')

# ----------------------------------------------------------------------------- abstract data and the game
def abstract(G):
    """per face: kind, key parts, and for each port the label it carries (Q if shared, else None)"""
    out = {}
    for f in G['faces']:
        T = L.T_of(*f); d = G['fd'][f]; kind, nm = L.face_name(f)
        Pd = L.BLOCK_PORT if kind == 'B' else L.WIN_PORT
        ports = {}
        for e in d['ports']:
            Q = frozenset(T[x] for x in range(6) if x not in e)
            ports[Pd[e][0]] = Q if len(G['owners'][Q]) == 2 else None
        if kind == 'B':
            out[f] = dict(kind='B', st=nm, c=len(d['H']), ports=ports)
        else:
            names = {v[0] for v in d['H'].values()}
            out[f] = dict(kind='W', s=nm, tile=frozenset(x for x in names if x[0] in 'ab'),
                          sing=frozenset(x for x in names if x[0] == 'S'), ports=ports)
    return out

def face_cost(fa, lab, bt, wt, k):
    """lab: dict label-name -> 0/1 (labels: Q (frozenset) for prices, ('mu', s) for singletons)"""
    pr = frozenset(n for n, Q in fa['ports'].items() if Q is not None and lab.get(Q, 0))
    if fa['kind'] == 'B':
        return bt[(fa['c'], frozenset(fa['ports']), pr)]
    s = fa['s']
    sl = 1 if s == 1 else lab[('mu', s)]
    su = 1 if s == k - 1 else 1 - lab[('mu', s + 1)]
    return wt[(fa['tile'], fa['sing'], frozenset(fa['ports']), pr, sl, su)]

def labels_of(A, k):
    Qs = sorted({Q for fa in A.values() for Q in fa['ports'].values() if Q is not None}, key=sorted)
    return Qs + [('mu', s) for s in range(2, k)]

def game_brute(A, k, bt, wt):
    labs = labels_of(A, k); best = None
    for bits in itertools.product((0, 1), repeat=len(labs)):
        lab = dict(zip(labs, bits))
        v = sum(face_cost(fa, lab, bt, wt, k) for fa in A.values())
        best = v if best is None else min(best, v)
    return best

def game_dp(A, k, bt, wt):
    """exact min by rows s = 1..k-1.  Row s = W(s), B(s,s+2..k).  State between row s and s+1: mu_{s+1} and the
    X(s,t) labels (t = s+2..k), only for labels that exist (shared facets on the cycles)."""
    fW = lambda s: (2 * s - 1, 2 * s + 2)
    fB = lambda s, t: (2 * s - 1, 2 * t)
    Xlab = lambda s, t: A[fB(s, t)]['ports'].get('Xlo') if s >= 1 and t >= s + 2 and fB(s, t) in A else None
    def Ylab(s, t):        # Y(s,t): lower face (s,t), Ylo there
        f = fW(s) if t == s + 1 else fB(s, t)
        return A[f]['ports'].get('Ylo') if f in A else None
    states = {(): Fr(0)}     # state = tuple of (label, bit) pairs carried into row s
    for s in range(1, k):
        newst = {}
        Xin_names = [Xlab(s - 1, t) for t in range(s + 1, k + 1)]  # X(s-1,t): upper face (s,t)
        mu_out = ('mu', s + 1) if s + 1 <= k - 1 else None
        Xout = [Xlab(s, t) for t in range(s + 2, k + 1)]
        Xout_l = [Q for Q in Xout if Q is not None]
        Ys = [Ylab(s, t) for t in range(s + 1, k)]                 # Y(s,t), t = s+1..k-1 (t = k has no upper face)
        for st, base in states.items():
            lab0 = dict(st)
            for mo in ((0, 1) if mu_out else (None,)):
                for xb in itertools.product((0, 1), repeat=len(Xout_l)):
                    lab = dict(lab0)
                    if mu_out:
                        lab[mu_out] = mo
                    lab.update(zip(Xout_l, xb))
                    # chain over Y labels: W(s) -- Y(s,s+1) -- B(s,s+2) -- Y(s,s+2) -- ... -- B(s,k)
                    chain = [fW(s)] + [fB(s, t) for t in range(s + 2, k + 1)]
                    dp = {(): Fr(0)}   # keyed by the value of the last Y label (or () if none)
                    prevY = None
                    for idx, f in enumerate(chain):
                        nextY = Ys[idx] if idx < len(Ys) else None
                        nd = {}
                        for py, val in dp.items():
                            for ny in ((0, 1) if nextY is not None else (None,)):
                                l2 = dict(lab)
                                if prevY is not None and py != ():
                                    l2[prevY] = py
                                if nextY is not None:
                                    l2[nextY] = ny
                                v = val + face_cost(A[f], l2, bt, wt, k)
                                kk = ny if nextY is not None else ()
                                if kk not in nd or v < nd[kk]:
                                    nd[kk] = v
                        dp = nd; prevY = nextY
                    rowmin = min(dp.values())
                    carry = []
                    if mu_out:
                        carry.append((mu_out, mo))
                    carry += list(zip(Xout_l, xb))
                    key = tuple(carry)
                    v = base + rowmin
                    if key not in newst or v < newst[key]:
                        newst[key] = v
        states = newst
    return min(states.values())

# ----------------------------------------------------------------------------- loading
def load_states(spec, every):
    out = []
    for fn in spec.split(','):
        D = json.load(open(fn))
        if isinstance(D, dict) and 'kept' in D:
            out += [dict(chi=r['chi'], N=D['N'], src=os.path.basename(fn), idx=i) for i, r in enumerate(D['kept'])]
            continue
        if isinstance(D, dict):
            D = D.get('states', [])
        out += [dict(g=r['g'], src=os.path.basename(fn), idx=i) for i, r in enumerate(D)]
    return out[::every]

if __name__ == '__main__':
    args = sys.argv[1:]
    logdir, outj = args[0], args[1]
    every = {}; nsplit = 3; sets = []
    i = 2
    while i < len(args):
        if args[i] == '--every':
            nm, v = args[i + 1].split('='); every[nm] = int(v); i += 2
        elif args[i] == '--split':
            nsplit = int(args[i + 1]); i += 2
        else:
            nm, fs = args[i].split('=', 1); sets.append((nm, fs)); i += 1
    bt, wt = load_tables(logdir)
    log = open(os.path.join(logdir, 'item3_game_vs_lp_%s.log' % '_'.join(nm for nm, _ in sets)), 'w')
    def P(*a):
        s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
    P('# command: python3 ' + ' '.join(sys.argv))
    rng = random.Random(11); res = []; tal = collections.Counter(); t0 = time.time()
    for nm, fs in sets:
        for st in load_states(fs, every.get(nm, 1)):
            chi = L.Chi.from_coords(st['g']) if 'g' in st else L.Chi.from_list(st['N'], st['chi'])
            G = build(chi); G['chi'] = chi; k = G['k']; V = 2 * k + 3
            lp = parity_lp(G)
            A = abstract(G)
            gv = game_dp(A, k, bt, wt)
            row = dict(set=nm, src=st['src'], idx=st['idx'], V=V, k=k, LP=round(lp, 6), game=str(gv),
                       iso3_noport=sum(1 for fa in A.values() if fa['kind'] == 'B' and fa['c'] == 3 and not fa['ports']),
                       iso3_noshared=sum(1 for fa in A.values() if fa['kind'] == 'B' and fa['c'] == 3
                                         and all(Q is None for Q in fa['ports'].values())),
                       nB=dict(collections.Counter(fa['c'] for fa in A.values() if fa['kind'] == 'B')))
            tag = '%s V=%d' % (nm, V)
            tal[tag + ' states'] += 1
            tal[tag + ' (R1) game >= LP - k^2'] += float(gv) >= lp - k * k - 1e-6
            tal[tag + ' game <= 0'] += gv <= 0
            tal[tag + ' game == LP - k^2'] += abs(float(gv) - (lp - k * k)) < 1e-6
            if float(gv) < lp - k * k - 1e-6:
                P('VIOLATION of Proposition R:', row)
            if k <= 4:
                gb = game_brute(A, k, bt, wt)
                tal[tag + ' DP == brute force'] += gb == gv
            # (R2) split LP == k^2 + table cost for random labels
            labs = labels_of(A, k)
            for _ in range(nsplit):
                lab = {l: rng.randint(0, 1) for l in labs}
                tau = {l: b for l, b in lab.items() if isinstance(l, frozenset)}
                mu = {l[1]: b for l, b in lab.items() if isinstance(l, tuple)}
                cost = sum(face_cost(fa, lab, bt, wt, k) for fa in A.values())
                ub = parity_lp(G, split=(tau, mu))
                tal[tag + ' (R2) split-LP == k^2 + table cost'] += abs(ub - (k * k + float(cost))) < 1e-6
                tal[tag + ' (R2) split-LP >= LP'] += ub >= lp - 1e-6
                tal[tag + ' (R2) label vectors'] += 1
                if abs(ub - (k * k + float(cost))) > 1e-6:
                    P('R2 MISMATCH', row, ub, k * k + float(cost))
            res.append(row)
    for kk in sorted(tal):
        P('%-60s %s' % (kk, tal[kk]))
    P('max game value:', max(Fr(r['game']) for r in res), '; elapsed %.0f s' % (time.time() - t0))
    json.dump(res, open(outj, 'w'))
