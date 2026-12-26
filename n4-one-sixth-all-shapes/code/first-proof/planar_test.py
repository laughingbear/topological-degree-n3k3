# reads lines of surfaces "a,b,c,d a,b,c,d ..." ; tests planarity of the graph of edges lying in exactly k tetrahedra, and of related graphs
import sys, itertools, networkx as nx, collections
res=collections.Counter()
for line in sys.stdin:
    line=line.strip()
    if ',' not in line: continue
    K=[tuple(map(int,t.split(','))) for t in line.split()]; d=collections.Counter(e for t in K for e in itertools.combinations(sorted(t),2))
    n=max(max(t) for t in K)+1
    for k in (3,4):
        G=nx.Graph([e for e in d if d[e]<=k]); res[(k,nx.check_planarity(G)[0])]+=1
    G=nx.Graph([e for e in d if d[e]==3]); res[('edges3',n,G.number_of_edges())]+=1
    odd=nx.Graph([e for e in d if d[e]%2]); res[('odd planar',nx.check_planarity(odd)[0])]+=1
for k in sorted(res,key=str): print(k,res[k])
