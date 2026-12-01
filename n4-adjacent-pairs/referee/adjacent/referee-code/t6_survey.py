# Section 6 from the survey logs, with my own parser and my own class enumeration
import re, sys, os, itertools, collections
SV = sys.argv[1]
def canon(U, V): return min(tuple(sorted((s * (u - r)) % V for u in U)) for r in range(V) for s in (1, -1))
def classes(V, h): return sorted({canon(U, V) for U in itertools.combinations(range(V), h) if 0 in U})
def gaps(U, V): U = sorted(U); h = len(U); return [(U[(i + 1) % h] - U[i]) % V for i in range(h)]
def load(V, h):
    out = {}; p = os.path.join(SV, f'p_{V}_{h}.txt')
    if not os.path.exists(p): return None
    for l in open(p):
        mm = re.match(r'\s+V=(\d+) h=(\d+) U=\(([\d, ]+)\): max sum = h\*b - (\w+)', l)
        if mm: out[tuple(int(t) for t in mm.group(3).replace(' ', '').split(',') if t)] = None if mm.group(4) == 'None' else int(mm.group(4))
    return out
def q_shape(U, V):
    g = gaps(U, V); h = len(g)
    if h < 3 or g.count(1) != 1: return False
    i = g.index(1); return g[(i - 1) % h] >= 3 and g[(i + 1) % h] >= 3
def r_shape(U, V): return all(x == 1 or x >= 3 for x in gaps(U, V))
def two_beside_pair(U, V):
    g = gaps(U, V); h = len(g); return any(g[i] == 2 and (g[(i - 1) % h] == 1 or g[(i + 1) % h] == 1) for i in range(h))
print('files present (V,h):', sorted((V, h) for V in range(5, 18) for h in range(1, 8) if load(V, h) is not None))
# completeness of the logs
for V in range(7, 17):
    for h in range(1, 7):
        sv = load(V, h)
        if sv is not None and set(sv) != set(classes(V, h)): print('  class list differs from mine', V, h, len(sv), len(classes(V, h)))
# 1. table of section 6
for V in (13, 15):
    b = (V - 3) // 2
    for h in (4, 5):
        sv = load(V, h); need = h * (h - 1) // 2; T = collections.defaultdict(lambda: [0, 0, 0, 0])
        for U in classes(V, h):
            g = gaps(U, V); key = (g.count(1), g.count(2)); d = sv[U]; r = T[key]
            r[0] += 1; r[1] += d is not None and d >= need; r[2] += d is not None and d < need; r[3] += d is None
        print(f'V={V} h={h}  (pairs, gaps of 2): [classes, law true, law false, over the deficit cap]  ', {k: v for k, v in sorted(T.items())})
# 2. every class where the pattern maximum exceeds the depth-law value (all odd V in the survey, all h)
print('\nclasses with pattern max > f (odd V):')
allfalse = []
for V in range(7, 17, 2):
    b = (V - 3) // 2
    for h in range(1, 7):
        sv = load(V, h)
        if sv is None: continue
        need = h * (h - 1) // 2
        for U, d in sorted(sv.items()):
            if d is not None and d < need:
                g = gaps(U, V); allfalse.append((V, h, U)); print(f'  V={V} h={h} U={U} gaps={g} excess={need - d}  pair:{1 in g} gap2:{2 in g} gap2 beside pair:{two_beside_pair(U, V)}  h<=b:{h <= b}')
print('  total', len(allfalse), '; all have a pair and a gap of 2:', all(1 in gaps(U, V) and 2 in gaps(U, V) for V, h, U in allfalse), '; all have a gap of 2 beside a pair:', all(two_beside_pair(U, V) for V, h, U in allfalse))
# converse: classes with a gap 2 beside a pair for which the law holds at pattern level
conv = collections.Counter()
for V in range(7, 17, 2):
    for h in range(2, 7):
        sv = load(V, h)
        if sv is None: continue
        for U, d in sv.items():
            if two_beside_pair(U, V): conv[(V, h, 'false' if (d is not None and d < h * (h - 1) // 2) else 'true')] += 1
            elif 1 in gaps(U, V) and 2 in gaps(U, V): conv[(V, h, 'pair+gap2 NOT beside: ' + ('false' if (d is not None and d < h * (h - 1) // 2) else 'true'))] += 1
print('  classes with a gap of 2 beside a pair / elsewhere, by outcome:', dict(sorted(conv.items())))
# 3. Theorem Q shapes in the survey
n = above = eq = nonecnt = 0; perV = collections.Counter()
for V in range(8, 17):
    b = (V - 3) // 2
    for h in range(3, 7):
        sv = load(V, h)
        if sv is None: continue
        for U, d in sv.items():
            if q_shape(U, V):
                n += 1; perV[V] += 1
                if d is None: nonecnt += 1; continue
                mx = h * b - d; lim = h * (V - 2 - h) // 2; above += mx > lim; eq += mx == lim
print(f'\nTheorem Q shapes (h>=3, V=8..16) in the survey: {n} classes {dict(perV)}; pattern max above floor(h(V-2-h)/2): {above}; equal: {eq}; over cap (so far below): {nonecnt}')
# 4. one pair, no gap of 2, odd V: pattern max relative to f
c = collections.Counter()
for V in range(7, 17, 2):
    b = (V - 3) // 2
    for h in range(2, 7):
        sv = load(V, h)
        if sv is None: continue
        for U, d in sv.items():
            g = gaps(U, V)
            if g.count(1) == 1 and 2 not in g: c['f' if d == h * (h - 1) // 2 else 'f-1' if d == h * (h - 1) // 2 + 1 else 'other:' + str(d)] += 1
print('one pair, no gap of 2, odd V: pattern max =', dict(c))
# 5. Conjecture R shapes with at least one block of size >= 2, not Q shapes
c = collections.Counter(); ex = []
for V in range(7, 17):
    b = (V - 3) // 2
    for h in range(2, 7):
        sv = load(V, h)
        if sv is None: continue
        for U, d in sv.items():
            g = gaps(U, V)
            if r_shape(U, V) and 1 in g:
                key = 'Q-shape or single pair' if (g.count(1) == 1) else 'two or more adjacencies'
                if d is None: c[(key, 'over cap: far below')] += 1; continue
                mx = h * b - d; lim2 = h * (V - 2 - h)
                c[(key, 'above' if 2 * mx > lim2 else 'equal' if 2 * mx >= lim2 - 1 else 'below')] += 1
                if 2 * mx > lim2: ex.append((V, h, U, mx, lim2 / 2))
print('Conjecture R shapes in the survey (pattern level):', dict(c)); print('  violations:', ex)
