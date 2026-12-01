# Lutz numbers of the named census spheres, by nauty canonical form of the vertex-facet incidence graph.
#   python3 lutzmap.py 3_manifolds_10_all.txt.gz ../data/spheres10.json.gz OUT.json
# Lutz's file: https://www3.math.tu-berlin.de/IfM/Nachrufe/Frank_Lutz/stellar/3_manifolds_10_all.txt.gz
import gzip, json, re, sys, pynauty
def cert(facets):
    vs = sorted({v for f in facets for v in f}); idx = {v: i for i, v in enumerate(vs)}; n = len(vs); m = len(facets)
    adj = {i: [] for i in range(n + m)}
    for j, f in enumerate(facets): adj[n + j] = [idx[v] for v in f]
    return pynauty.certificate(pynauty.Graph(n + m, adjacency_dict=adj, vertex_coloring=[set(range(n)), set(range(n, n + m))]))
txt = gzip.open(sys.argv[1], 'rt').read(); lut = {}
for mm in re.finditer(r'manifold_3_10_(\d+)=(\[\[.*?\]\])', txt, re.S):
    lut[cert(json.loads(mm.group(2).replace('\n', '').replace(' ', '')))] = int(mm.group(1))
print('Lutz entries', len(lut))
sph = json.load(gzip.open(sys.argv[2]))
out = {i: lut.get(cert(sph[i])) for i in (128691, 57765, 15321, 75443, 76249, 101272, 107236, 107427, 49158, 0, 198)}
print(out); json.dump(out, open(sys.argv[3], 'w'))
