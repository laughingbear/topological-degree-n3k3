"""P360: structure of the F* certificates.  For each relation: kind (window a / end block (a,b)), and its 4 facets as 4-subsets of the
6-set T written in T-positions 0..5 (T sorted: triangles = positions 012 and 345), with H marked.  Tables: usage by position, relation
patterns, residual on non-H facets, savings vs need."""
import sys, os, json, collections
from fractions import Fraction as Fr
N = int(sys.argv[1]); files = sys.argv[2:]; ALL = (1 << N) - 1; k = (N - 2) // 2; k2 = k * k
H = {}
for i in range(1, N):
    for j in range(i + 2, N): H[ALL ^ ((1 << (i - 1)) | (1 << i) | (1 << (j - 1)) | (1 << j))] = (i, j)
def bl(x): return [v for v in range(N) if x >> v & 1]
pos_use = collections.Counter(); pat = collections.Counter(); nrel = collections.Counter(); nonH_res = 0; tot = 0; save = collections.Counter()
kinds_per_cert = collections.Counter(); n_nonH_rel = collections.Counter(); weightsum = collections.Counter()
for f in files:
    for C in json.load(open(f)):
        tot += 1; fl = C['facets']; res = collections.defaultdict(Fr)
        for F in fl:
            if F in H: pass
        rels = C['relations']; nrel[len(rels)] += 1
        kinds = collections.Counter()
        for r in rels:
            a, b = r['a'], r['b']; kind = 'W%d' % a if b == a + 3 else 'E(%d,%d)' % (a, b); kinds['W' if b == a + 3 else 'E'] += 1
            pos_use[kind] += 1; weightsum[kind] += Fr(r['mu'])
            T = [a - 1, a, a + 1, b - 1, b, b + 1]; tp = {v: p for p, v in enumerate(T)}
            desc = []
            for p, t in enumerate(r['q']):
                F = fl[t]; comp = bl(ALL ^ F); code = ''.join(str(tp[v]) for v in comp)
                desc.append(code + ('H' if F in H else 'n'))
            nh = sum(not d.endswith('H') for d in desc); n_nonH_rel[nh] += 1
            pat[('W' if b == a + 3 else 'E', tuple(desc))] += 1
        kinds_per_cert[(kinds['W'], kinds['E'])] += 1
        save[(C['U'], C['U'] - Fr(C['cost']))] += 1
print('certificates', tot)
print('relations per certificate:', dict(sorted(nrel.items())))
print('(#window relations, #end-block relations) per certificate, top 12:', kinds_per_cert.most_common(12))
print('usage by position:', dict(sorted(pos_use.items())))
print('non-H facets per relation:', dict(sorted(n_nonH_rel.items())))
print('(U, U - cost) top 15:', sorted(save.items())[:15])
print('relation patterns (kind, facets as complement positions in T; H / n), top 25:')
for (kd, d), c in pat.most_common(25): print('  ', kd, d, c)
