"""Check Lemma 2 (orientation formula) and Lemma 3 (transition alternation) on every F* face of every saved state.
Lemma 2: sigma(F_uv) = delta_T * dir(min->max along the cycle) * (-1)^{e(u,v)}, e = # labels outside T strictly between t_u and t_v.
Lemma 3 (window): mixed-parity edges, with tau = sigma for even<odd and -sigma for odd<even, alternate around the cycle.
Lemma 3 (end block): cross edges (one endpoint in each triangle) alternate in sigma."""
import sys, json, collections
from lib361 import *
N = int(sys.argv[1]); stat = collections.Counter(); seen = set()
for f in sys.argv[2:]:
    for s in json.load(open(f)):
        key = frozenset(s['facets'])
        if key in seen: continue
        seen.add(key); X = Cx(N, s['facets'])
        for (a, b), e in X.cyc.items():
            if not e: continue
            T = (a - 1, a, a + 1, b - 1, b, b + 1); m = len(e)
            # vertex order along the polygon
            vs = []
            for i in range(m):
                u = set(e[i]['uv']) & set(e[(i + 1) % m]['uv']); assert len(u) == 1; vs.append(u.pop())
            # edge i joins vs[i-1] and vs[i]
            dl = set()
            for i in range(m):
                u, v = vs[i - 1], vs[i]; assert set((u, v)) == set(e[i]['uv'])
                d = 1 if u < v else -1; lo, hi = min(T[u], T[v]), max(T[u], T[v])
                ee = sum(1 for x in range(lo + 1, hi) if x not in T)
                dl.add(e[i]['sig'] * d * (-1) ** ee)
            stat['L2 ok' if len(dl) == 1 else 'L2 FAIL'] += 1
            win = (b == a + 3)
            seq = []
            for x in e:
                u, v = sorted(x['uv'])
                if win:
                    if (u + v) % 2 == 1: seq.append(x['sig'] if u % 2 == 0 else -x['sig'])
                else:
                    if (u < 3) != (v < 3): seq.append(x['sig'])
            ok = len(seq) % 2 == 0 and all(seq[i] != seq[(i + 1) % len(seq)] for i in range(len(seq)))
            stat[('L3 ok ' if ok else 'L3 FAIL ') + ('W' if win else 'E')] += 1
            stat[('ntrans', 'W' if win else 'E', len(seq))] += 1
print('N', N, 'states', len(seen), dict(stat))
