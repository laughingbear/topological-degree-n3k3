"""Cell excess by zone.  cells (a,b), 0<=a<b<=n (phantom arcs 0, n+1); c = # crossing pairs in the cell; nom = 2 if >= 3 valid pairs else 1.
Zones: P = phantom (a = 0 or b = n); D = b <= a+2; W = window b = a+3; E = F* end block (a = 1 or b = n-1, gap >= 5); G4 = gap-4 end/inner blocks;
I = other interior far cells.  Prints per-zone max/min of sum(c - nom) and checks the identity 4(U - k^2) = sum (c - nom)."""
import sys, json, collections
from lib361 import Setting
def zone(a, b, n):
    if a == 0 or b == n: return 'P'
    if b <= a + 2: return 'D'
    if b == a + 3: return 'W'
    if (a == 1 or b == n - 1) and b - a >= 5: return 'E'
    if b - a == 4: return 'G4'
    return 'I'
def analyse(N, cross):
    n = N - 1; k = (N - 2) // 2; out = collections.Counter()
    for a in range(0, n):
        for b in range(a + 1, n + 1):
            pr = [(i, j) for i in (a, a + 1) for j in (b, b + 1) if 1 <= i and j <= n and j >= i + 2]
            if not pr: continue
            nom = 2 if len(pr) >= 3 else 1; c = sum(p in cross for p in pr)
            out[zone(a, b, n)] += c - nom
    return out
if __name__ == '__main__':
    N = int(sys.argv[1]); S = Setting(N); k2 = S.k ** 2
    mx = collections.defaultdict(lambda: -99); mn = collections.defaultdict(lambda: 99); cnt = 0; idbad = 0
    for f in sys.argv[2:]:
        for s in json.load(open(f)):
            cross = {S.H[F] for F in s['facets'] if F in S.H}
            z = analyse(N, cross); cnt += 1
            if sum(z.values()) != 4 * (len(cross) - k2): idbad += 1
            for key in ('P', 'D', 'W', 'E', 'G4', 'I'):
                mx[key] = max(mx[key], z[key]); mn[key] = min(mn[key], z[key])
            tot = z['I'] + z['G4']; mx['I+G4'] = max(mx['I+G4'], tot)
    print('N', N, 'states', cnt, 'identity failures', idbad)
    for key in ('P', 'D', 'W', 'E', 'G4', 'I', 'I+G4'): print(' zone', key, 'sum(c-nom) range', mn[key] if key in mn else '', '..', mx[key])
