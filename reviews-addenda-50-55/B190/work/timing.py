import time, geo
lines = open('../data/neighborly11_4inscribed.txt').readlines()
t=time.time()
for ln in lines[:20]:
    i,P = geo.parse_fraclist(ln); chi = geo.chirotope(P); F = geo.facets(chi, len(P))
print((time.time()-t)/20, len(P), len(F), P[0])
