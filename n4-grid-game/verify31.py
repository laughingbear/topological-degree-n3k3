"""verify31.py -- reruns the exact checks behind the thirty-first addendum (n4-grid-game) that need no project library.
Python 3 only (fractions); a few seconds. Run from this folder:  python3 verify31.py
  1. Table 31.1 read-off (all 165 entries of code/p375/out/table375.log): single-valued; unpriced -2,-1,0,+1,0 for c = 0..4; the change
     on pricing is = #priced ports (mod 2) in every entry except B2 with all four ports priced (Proposition 31.14, block half).
  2. Proposition 31.16: data/selA.json index 0 (V = 15, k = 6) is generic (all triple determinants exact and nonzero) and has the
     port-free B2 block B(1,5).
  3. Proposition 31.18 (b): the k = 7 path data/x2_clean_k7.json -- 560 exact nonzero signs; the blocks with three crossing tile pairs
     and no shared port are exactly B(1,7), ..., B(5,7), each with only the partnerless Ylo port; the B0 blocks are B(1,3), B(1,4),
     B(2,4). (The payment count -- 3 free units at radius 2 -- needs the window table: code/p390/check_ce391.py with the project library,
     or the batch-13 referee's x2_check_stored.py in referee/referee-batch13B-2026-12-11.zip.)
The heavier checks (both tables from all 23,808 chirotopes, Proposition R on random labels, the run lemma, the census numbers) are rerun by
the referees' own code in referee/*.zip.
"""
import os, sys, re, json, itertools, collections
from fractions import Fraction as Fr
H = os.path.dirname(os.path.abspath(__file__)); ok = True

def report(name, cond, detail=''):
    global ok
    ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + name + (('  ' + detail) if detail else ''), flush=True)

# 1. block table
rows = {}; multi = 0
for line in open(os.path.join(H, 'code', 'p375', 'out', 'table375.log')):
    m = re.match(r"c=(\d) shared=\[(.*?)\] tau=\[(.*?)\] :: \{(.*)\}", line.strip())
    if not m: continue
    c = int(m.group(1)); sh = tuple(sorted(x for x in m.group(2).split(',') if x))
    pr = tuple(sorted(p.split('=')[0] for p in m.group(3).split(',') if p.endswith('=1')))
    vals = set(float(v.split(':')[0].strip("' ")) for v in m.group(4).split(','))
    multi += len(vals) > 1; rows[(c, sh, pr)] = vals.pop()
keys = set((c, sh) for c, sh, _ in rows)
unpriced = sorted(set((c, rows[(c, sh, ())]) for c, sh in keys))
odd = [(c, sh, pr) for (c, sh, pr), v in rows.items() if (v - rows[(c, sh, ())] - len(pr)) % 2 != 0]
report('1 Table 31.1 read-off', len(rows) == 165 and multi == 0 and unpriced == [(0, -2.0), (1, -1.0), (2, 0.0), (3, 1.0), (4, 0.0)]
       and len(odd) == 1 and odd[0][0] == 2 and len(odd[0][2]) == 4,
       '%d entries, %d keys, unpriced %s, odd-parity entries %s' % (len(rows), len(keys), unpriced, odd))

def det3(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])
def crossing(g, Q):
    a, b, c, d = [g[i] for i in sorted(Q)]
    co = [det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c)]
    return all(x > 0 for x in co) or all(x < 0 for x in co)
def blocks(g, k):
    """for each parity block (s,t), t >= s+2: c (crossing tile pairs) and which ports lie on the face cycle"""
    out = {}
    for s in range(1, k + 1):
        for t in range(s + 2, k + 1):
            a, b = 2 * s - 1, 2 * t; T = [a - 1, a, a + 1, b - 1, b, b + 1]
            on = lambda u, v: crossing(g, [x for x in T if x not in (T[u], T[v])])
            c = sum(on(u, v) for u, v in ((2, 5), (2, 3), (0, 5), (0, 3)))
            out[(s, t)] = (c, {p for p, (u, v) in (('Xlo', (0, 1)), ('Xup', (1, 2)), ('Ylo', (3, 4)), ('Yup', (4, 5))) if on(u, v)})
    return out
def shared(p, s, t, k):
    return not ((p == 'Xup' and s == 1) or (p == 'Ylo' and t == k))
def zero_dets(g):
    return sum(det3(g[i], g[j], g[l]) == 0 for i, j, l in itertools.combinations(range(len(g)), 3))

# 2. port-free B2 in selA.json index 0
st = json.load(open(os.path.join(H, 'data', 'selA.json')))[0]
g = [[Fr(repr(x)) for x in p] for p in st['g']]; k = st['k']; B = blocks(g, k)
pf = sorted(pos for pos, (c, ports) in B.items() if c == 2 and not ports)
report('2 Proposition 31.16 state', st['V'] == 15 and k == 6 and zero_dets(g) == 0 and (1, 5) in pf,
       'V %d, k %d, zero determinants %d, port-free B2 blocks %s' % (st['V'], k, zero_dets(g), pf))

# 3. the k = 7 counterexample
d = json.load(open(os.path.join(H, 'data', 'x2_clean_k7.json')))
g = [[Fr(str(x)) for x in p] for p in d['g']]; k = d['k']; B = blocks(g, k)
iso = sorted(pos for pos, (c, ports) in B.items() if c == 3 and not any(shared(p, pos[0], pos[1], k) for p in ports))
iso_ports = {pos: sorted(B[pos][1]) for pos in iso}
b0 = sorted(pos for pos, (c, _) in B.items() if c == 0)
report('3 Proposition 31.18 (b) path', len(g) == 16 and zero_dets(g) == 0 and iso == [(1, 7), (2, 7), (3, 7), (4, 7), (5, 7)]
       and all(v == ['Ylo'] for v in iso_ports.values()) and b0 == [(1, 3), (1, 4), (2, 4)],
       'N %d, zero determinants %d, isolated B3 %s, B0 %s' % (len(g), zero_dets(g), iso, b0))

print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED'); sys.exit(0 if ok else 1)
