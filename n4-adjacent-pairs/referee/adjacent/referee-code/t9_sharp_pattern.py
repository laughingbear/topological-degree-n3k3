# Sharpness of Theorem Q's hypothesis at the level of sign patterns, from the survey logs (my own parser, t6_survey functions re-implemented here)
import re, sys, os, itertools, collections
SV = sys.argv[1]
def gaps(U, V): U = sorted(U); h = len(U); return [(U[(i + 1) % h] - U[i]) % V for i in range(h)]
def load(V, h):
    out = {}; p = os.path.join(SV, f'p_{V}_{h}.txt')
    if not os.path.exists(p): return {}
    for l in open(p):
        mm = re.match(r'\s+V=(\d+) h=(\d+) U=\(([\d, ]+)\): max sum = h\*b - (\w+)', l)
        if mm: out[tuple(int(t) for t in mm.group(3).replace(' ', '').split(',') if t)] = None if mm.group(4) == 'None' else int(mm.group(4))
    return out
res = collections.defaultdict(lambda: collections.Counter()); ex = collections.defaultdict(list)
for V in range(7, 17):
    b = (V - 3) // 2
    for h in range(3, 7):
        for U, d in load(V, h).items():
            g = gaps(U, V); n1 = g.count(1)
            if n1 == 1:
                i = g.index(1); nb = (g[(i - 1) % h], g[(i + 1) % h])
                if min(nb) >= 3: kind = 'Q shape'
                else: kind = 'one pair, a vertex at distance 2 from it'
            elif n1 == 2:
                idx = [i for i in range(h) if g[i] == 1]
                adjacent_ones = (idx[1] - idx[0]) in (1, h - 1)
                if not all(x == 1 or x >= 3 for x in g): continue
                kind = 'pair + block of 3 ... no: block of three, rest far' if adjacent_ones else 'two pairs, all other gaps >= 3 (= pair + Z with two adjacent vertices)'
                if adjacent_ones: continue
            else: continue
            if d is None: res[kind][('below', h <= b)] += 1; continue
            mx = h * b - d; lim2 = h * (V - 2 - h); r = 'ABOVE' if 2 * mx > lim2 else 'equal' if 2 * mx >= lim2 - 1 else 'below'
            res[kind][(r, h <= b)] += 1
            if r == 'ABOVE' and len(ex[kind, h <= b]) < 6: ex[kind, h <= b].append((V, U, mx, lim2 / 2))
for kind in res:
    print(kind)
    for inr in (True, False):
        print(f'   h {"<=" if inr else ">"} b:', {r: res[kind][(r, inr)] for r in ('below', 'equal', 'ABOVE')}, ' examples above (V,U,pattern max,h(V-2-h)/2):', ex[kind, inr])
