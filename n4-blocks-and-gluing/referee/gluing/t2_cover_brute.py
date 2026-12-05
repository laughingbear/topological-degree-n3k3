# t2_cover_brute.py -- referee: coverage of a levelled cover by BRUTE FORCE (no SAT): enumerate every sign vector phi on the 4-subsets of the fixed block F
# (3-block: 2^5, 4-block: 2^15), keep those satisfying the relations inside F ((R) on 5-sets meeting U, GP pairs meeting U -- the same in T, T' and T''),
# evaluate FIX(phi) explicitly, and check that every such phi with FIX = f lies in a cube of level f. Also reports the exact FIX range and its histogram.
# Usage: python3 t2_cover_brute.py V u0,u1,.. case_file ...
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_enc as RE
V = int(sys.argv[1]); U = tuple(int(x) for x in sys.argv[2].split(',')); F = set()
for u in U: F |= {(u - 1) % V, u, (u + 1) % V}
st = [x for x in F if (x - 1) % V not in F][0]; block = [(st + i) % V for i in range(len(F))]; fix_edges = block[:-1]
E = RE.Ref(V); P = sorted(F)
for Q in itertools.combinations(P, 5):
    if set(Q) & set(U): E.R(Q)
for six in itertools.combinations(P, 6):
    for pr in itertools.combinations(six, 2):
        if set(pr) & set(U): E.GP(six, pr)
fours = [frozenset(s) for s in itertools.combinations(P, 4)]
for s in fours: E.x(s)
cl = [[(abs(l), l > 0) for l in c] for c in E.hard]
slots = []                                   # FIX slots: (list of (sign, 4-set)) per slot
for i, u in enumerate(U):
    for e in fix_edges:
        if e in RE.slot_edges(V, u):
            slots.append([(pt * RE.perm_parity(T) * (-1 if len(set(T) & set(U[:i])) % 2 else 1), frozenset(T)) for pt, T in zip(RE.SLOT_PATTERN, RE.slot_tuples(V, u, e))])
levels = {}
for fn in sys.argv[3:]:
    d = json.load(open(fn)); levels.setdefault(d['LEVEL'], [])
    levels[d['LEVEL']] += [[(frozenset(x % V for x in fq), s) for fq, s in c['cube']] for c in d['cases']]
hist = {}; uncovered = {}; nfeas = 0
for bitsv in itertools.product((1, -1), repeat=len(fours)):
    val = {E.vid[s]: b for s, b in zip(fours, bitsv)}
    if not all(any((val[v] > 0) == pos for v, pos in c) for c in cl): continue
    nfeas += 1; phi = dict(zip(fours, bitsv)); fix = 0
    for sl in slots:
        vals = [sg * phi[T] for sg, T in sl]
        fix += 1 if all(v == 1 for v in vals) else (-1 if all(v == -1 for v in vals) else 0)
    hist[fix] = hist.get(fix, 0) + 1
    if not any(all(phi[fq] == s for fq, s in cube) for cube in levels.get(fix, [])): uncovered[fix] = uncovered.get(fix, 0) + 1
print(json.dumps({'V': V, 'U': U, 'nF': len(F), 'n_fix_slots': len(slots), 'phi_total': 2 ** len(fours), 'phi_satisfying_F_relations': nfeas, 'FIX_histogram': dict(sorted(hist.items())),
                  'levels_in_files': {f: len(c) for f, c in sorted(levels.items())}, 'uncovered_by_level': uncovered, 'COVERED': not uncovered}))
