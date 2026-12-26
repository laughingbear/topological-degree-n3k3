import itertools
try:
    import networkx as nx
except ImportError: raise SystemExit("no networkx")
def G(p,m,merge={}):   # a-b graph: b_j ~ a_(j-k)
    g=nx.Graph()
    for j in range(1,p+1):
        for k in range(1,m+1):
            i=j-k; g.add_edge(('b',j),('a',merge.get(i,i)))
    return g
print("a-b graph planar? rows p, cols m=2..9")
for p in range(2,10):
    print(p,[(m,nx.check_planarity(G(p,m))[0], (p-2)*(m-4)<=2) for m in range(2,10)])
# coincidences a_i=a_i' are allowed only if no j sees both; all such partitions
def merges(p,m):
    I=list(range(1-m,p)); N={i:{j for j in range(1,p+1) if 1<=j-i<=m} for i in I}
    def rec(t,cl):
        if t==len(I): yield {i:c[0] for c in cl for i in c}; return
        i=I[t]
        for c in cl:
            if all(not N[i]&N[x] for x in c):
                c.append(i); yield from rec(t+1,cl); c.pop()
        cl.append([i]); yield from rec(t+1,cl); cl.pop()
    yield from rec(0,[])
for p,m in [(3,6),(3,7),(4,4),(4,5),(4,6),(5,4),(5,5),(6,4),(7,3),(8,3)]:
    tot=0;ok=[]
    for me in merges(p,m):
        tot+=1
        if nx.check_planarity(G(p,m,me))[0]: ok.append({i:c for i,c in me.items() if i!=c})
    print((p,m),"coincidence patterns",tot,"planar",len(ok),ok[:4])
print("K33 minus nothing planar:",nx.check_planarity(nx.complete_bipartite_graph(3,3))[0])
