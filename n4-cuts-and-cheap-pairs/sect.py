import numpy as np, itertools
from lab import cyclic
def sections(C):
    V=len(C); vals=set()
    for a,b,c in itertools.combinations(range(V),3):
        _,_,vt=np.linalg.svd(np.array([C[a],C[b],C[c]])); s=np.sign(C@vt[3])
        for e in itertools.product((-1,1),repeat=3):
            t=s.copy(); t[a],t[b],t[c]=e; vals.add(int((t!=np.roll(t,-1)).sum()))
    return sorted(vals)
for V in (9,11,13,15): print("cyclic",V,"numbers of edges cut by a hyperplane:",sections(cyclic(V)))
M={"V11d8":[[785,-540,22,302],[-877,414,240,55],[378,204,877,216],[-508,-392,-743,-193],[-425,-751,355,359],[331,690,-463,-448],[10,-919,11,-393],[40,852,-422,307],[596,73,86,-795],[194,-477,-566,644],[-184,827,520,-106]],
"V12d9":[[-1388,-2817,1013,-392],[-428,397,-410,-1495],[1841,-1250,840,2283],[534,1711,-836,709],[-92,-1174,842,-693],[155,-65,-306,-534],[749,-489,-98,1124],[-1453,949,66,-1110],[1210,-845,-1919,-329],[-959,680,1522,480],[-263,-119,-690,225],[115,225,770,-70]]}
for k,v in M.items(): print(k,sections(np.array(v,float)))
