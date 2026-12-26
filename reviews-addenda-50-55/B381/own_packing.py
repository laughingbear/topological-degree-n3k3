import sys, itertools
sys.argv=sys.argv[:1]
from own_r2 import mis
for m in (5,6,7,8):
    nodes=list(itertools.combinations(range(m),3))
    adj={x:[y for y in nodes if y!=x and len(set(x)&set(y))>=2] for x in nodes}
    print('m=%d: most triangles on m points, no two with two common corners: %d'%(m,mis(nodes,adj)))
