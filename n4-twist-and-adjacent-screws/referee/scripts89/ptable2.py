import sys,math,random,json; sys.path.insert(0,'/home/claude/review89/rev')
import ptable as T   # reruns P tables (cheap) and defines full()
from core89 import twist
r=random.Random(7)
def screw(V,a,b,M=10**6,eps=40):
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
keys=['x','x2','xH','xQ','sigma','lk(H,-Q)','b','a_opt','half_sum_beta','half_sum_mu','sum_ceil_beta','mpar','mcross','A','B','beta','lambda_j']
for name,(V,a,b) in (('screw(12;3,4)',(12,3,4)),('screw(16;4,5)',(16,4,5))):
    G=screw(V,a,b)
    for tag,X in (('G',G),('G*',twist(G))):
        R=T.full(X); print(name,tag,json.dumps({k:R[k] for k in keys}),flush=True)
