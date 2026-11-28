"""Small consistency checks between files."""
import sys, json
sys.path.insert(0, '/home/claude/referee')
from lib import *
import pynauty
def cert(F, V):
    adj = {v: [] for v in range(V)}
    for i, G in enumerate(F):
        for x in G: adj[x].append(V + i)
    return pynauty.certificate(pynauty.Graph(V + len(F), adjacency_dict=adj, vertex_coloring=[set(range(V)), set(range(V, V + len(F)))]))
S10 = load('data/spheres10.json.gz'); N10 = load('data/neighbourly_10.json'); s8 = load('data/sat8_idx.json')
out = {}
nb = [i for i in s8 if len(S10[i]) == 35]
cn = {cert(norm(N10[i]), 10): i for i in (73, 74, 943)}
out['neighbourly members of sat8_idx'] = nb
out['they are isomorphic to neighbourly_10 indices'] = [cn.get(cert(norm(S10[i]), 10)) for i in nb]
# which neighbourly_10 index is the cyclic polytope C(10,4)?  and the polytope_N10 boundary: which spheres10 index?
import itertools
V = 10
def gale(S):
    S = set(S)
    return all(not (i not in S and j not in S and sum(1 for x in S if i < x < j) % 2) for i in range(V) for j in range(i + 1, V))
cyc = cert(norm([S for S in itertools.combinations(range(V), 4) if gale(S)]), 10)
out['C(10,4) is neighbourly_10 index'] = [i for i, F in enumerate(N10) if cert(norm(F), 10) == cyc]
out['len(sat8_idx)'] = len(s8); out['sat8 distinct'] = len(set(s8)); out['101272 in sat8'] = 101272 in s8
ob = load('ours_results/beta10.json')
out['ours_results/beta10.json rows'] = len(ob); out['beta10 max beta row'] = max(ob, key=lambda r: r[3])
out['beta10 rows = 154 (E<=31) + 39'] = (len(ob) == 193)
print(json.dumps(out, indent=1))
json.dump(out, open('/home/claude/referee/out_extra_checks.json', 'w'), indent=1)
