"""P382 (2): is the full-chain change of an end window (E option: one shared port, best-sigma change -1) decided by the keys of the
windows within radius r, over all key chains whose consecutive pairs are SAT (pair382)?  Exact: every chain-end placement (closed sides
fix sigma = 1; open sides leave the outer bit free); sides collapse to side functions f(x, b) (min cost of the side windows given the outer
bit x and the bit b next to the centre); a combination is DECIDED if minP - min0 is the same for every outer-bit value.
usage: python3 lemma382.py TABLES_DIR PAIRTABLE.json OUT.json LOG R [--nosat]"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
tabdir, ptf, outj, logf, R = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
NOSAT = '--nosat' in sys.argv
log = open(logf, 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
P('# command: python3 ' + ' '.join(sys.argv))
INF = 10 ** 6
WT = {}
for k, v in json.load(open(os.path.join(tabdir, 'own_window_table.json'))):
    WT[(frozenset(k[0]), frozenset(k[1]), frozenset(k[2]), frozenset(k[3]), k[4], k[5])] = Fr(v)
def ks(K): return '|'.join(','.join(sorted(p)) for p in K)
KEYS = sorted(set((t, s, p) for (t, s, p, pr, a, b) in WT), key=ks)
PT = json.load(open(ptf)); SAT = set((a, b) for a, b in PT['sat'])
def ok_pair(K1, K2):
    if NOSAT: return ('Su' in K1[1]) == ('Sl' in K2[1])
    return (ks(K1), ks(K2)) in SAT
def w(K, pr, sl, su): return WT[(K[0], K[1], K[2], frozenset(pr), sl, su)]
def best(K, pr): return min(w(K, pr, a, b) for a in (0, 1) for b in (0, 1))
def norm(f):
    m = min(v for v in f.values() if v < INF)
    return tuple(sorted(((-1 if kk[0] is None else kk[0], -1 if kk[1] is None else kk[1]), (v - m) if v < INF else INF) for kk, v in f.items()))
_CH = {}
def chains(a):
    if a not in _CH:
        cur = [(K,) for K in KEYS]
        for _ in range(a - 1):
            cur = [c + (K,) for c in cur for K in KEYS if ok_pair(c[-1], K)]
        _CH[a] = cur
    return _CH[a]
def left_funcs(a, closed):
    out = collections.defaultdict(dict)
    for chain in chains(a):
        xs = (None,) if closed else (0, 1)
        f = {}
        for x in xs:
            for b in (0, 1):
                best_ = INF
                for ys in itertools.product((0, 1), repeat=a - 1):
                    bits = list(ys) + [b]
                    v = 0; sl = 1 if x is None else x
                    for i, K in enumerate(chain):
                        su = 1 - bits[i]; v += w(K, (), sl, su); sl = bits[i]
                    best_ = min(best_, v)
                f[(x, b)] = best_
        out[chain[-1]].setdefault(norm(f), chain)
    return out
def right_funcs(a, closed):
    out = collections.defaultdict(dict)
    for chain in chains(a):
        zs = (None,) if closed else (0, 1)
        g = {}
        for z in zs:
            for b in (0, 1):
                best_ = INF
                for ys in itertools.product((0, 1), repeat=a - 1):
                    bits = [b] + list(ys)
                    v = 0
                    for i, K in enumerate(chain):
                        sl = bits[i]; su = (1 if z is None else z) if i == a - 1 else 1 - bits[i + 1]
                        v += w(K, (), sl, su)
                    best_ = min(best_, v)
                g[(b, z)] = best_
        out[chain[0]].setdefault(norm(g), chain)
    return out
def e_options(K, first, last):
    z = best(K, ())
    return [p for p in sorted(K[2]) if not ((first and p == 'Xup') or (last and p == 'Ylo')) and best(K, (p,)) - z == -1]
def delta(f, K0, pr, g):
    fd = dict(f) if f is not None else None; gd = dict(g) if g is not None else None
    xs = sorted(set(x for x, b in fd)) if fd is not None else [None]
    zs = sorted(set(z for b, z in gd)) if gd is not None else [None]
    vals = set()
    for x in xs:
        for z in zs:
            def tot(prc):
                best_ = INF
                for b in ((0, 1) if fd is not None else (1,)):
                    for b2 in ((0, 1) if gd is not None else (0,)):
                        sl = b; su = 1 - b2
                        v = w(K0, prc, sl, su)
                        if fd is not None: v += fd[(x, b)]
                        if gd is not None: v += gd[(b2, z)]
                        best_ = min(best_, v)
                return best_
            vals.add(tot(pr) - tot(()))
    return vals
t0 = time.time()
summary = collections.Counter(); undecided = []
import random
RNG = random.Random(382); nseen = collections.Counter(); undec_by_tag = collections.defaultdict(list)
for dl in range(0, R + 1):
    for dr in range(0, R + 1):
        lclosed = dl < R; rclosed = dr < R
        LF = left_funcs(dl, lclosed) if dl else None
        RF = right_funcs(dr, rclosed) if dr else None
        first = (dl == 0); last = (dr == 0)
        tag = ('L%d%s' % (dl, 'c' if lclosed else 'o'), 'R%d%s' % (dr, 'c' if rclosed else 'o'))
        for K0 in KEYS:
            for p in e_options(K0, first, last):
                lefts = [(None, None)] if LF is None else [(f, ch) for Km1, fs in LF.items() if ok_pair(Km1, K0) for f, ch in fs.items()]
                rights = [(None, None)] if RF is None else [(g, ch) for Kp1, gs in RF.items() if ok_pair(K0, Kp1) for g, ch in gs.items()]
                for f, chl in lefts:
                    for g, chr_ in rights:
                        vals = delta(f, K0, (p,), g)
                        if len(vals) == 1:
                            summary[(tag, 'decided', int(next(iter(vals))))] += 1
                        else:
                            summary[(tag, 'UNDECIDED')] += 1
                            rec = dict(tag=tag, left=[ks(K) for K in chl] if chl else [], centre=ks(K0), port=p,
                                       right=[ks(K) for K in chr_] if chr_ else [], vals=sorted(int(v) for v in vals))
                            nseen[tag] += 1; bucket = undec_by_tag[tag]
                            if len(bucket) < 2000: bucket.append(rec)
                            elif RNG.random() < 2000 / nseen[tag]: bucket[RNG.randrange(2000)] = rec
undecided = [r for b in undec_by_tag.values() for r in b]   # reservoir sample, <= 2000 per placement
tot = collections.Counter()
for kk, v in sorted(summary.items(), key=str):
    P('%-46s %s' % (kk, v)); tot[kk[1]] += v
P('TOTAL', dict(tot), ' interior (both sides open) undecided:', sum(v for kk, v in summary.items() if kk[1] == 'UNDECIDED' and kk[0][0].endswith('o') and kk[0][1].endswith('o')))
json.dump(dict(argv=sys.argv, summary=[[list(map(str, k)), v] for k, v in summary.items()], undecided=undecided), open(outj, 'w'))
P('elapsed %.0f s' % (time.time() - t0))
