import sys,random; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *
import itertools
P=[(-88, -1990, 1746, -3466), (3459, 1911, -829, 166), (-2644, 2155, -3996, 1035), (-2827, -2363, 3321, 1218), (3786, -2078, 2712, -858), (223, 3035, -3733, -3463), (-2384, 819, 2437, 2163), (3193, -3786, -221, 3633), (-104, -2074, -2286, -2683), (785, 2159, 1963, -3452), (2124, 3610, 216, 3935), (-2415, -2746, -1732, 1675)]
r=random.Random(5)
for m in (2,3):
    C=[tuple(10**4*c+r.randint(-5000,5000) for c in P[j]) for k in range(m) for j in range(len(P))]
    gen=all(det4(*[C[i] for i in c])!=0 for c in itertools.combinations(range(len(C)),4))
    x=x_(C); x2s=x2_(twist(C)); Vc=len(C)
    print('m',m,'V',Vc,'generic',gen,'x',x,'x2*',x2s,'(x+2x2*)/V^2',(x+2*x2s)/Vc**2,'(x+3x2*)/V^2',(x+3*x2s)/Vc**2,flush=True)
