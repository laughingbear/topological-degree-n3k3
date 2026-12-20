import sys, random, time
sys.path[:0]=['/home/claude/review78']
from memb import *
import bf
sys.path.insert(0,'/home/claude/review78/rev'); import mycert
out=[]
for s in range(int(sys.argv[1])):
    n=[6,7,8][s%3]; H,qs=mycert.instance(n,9000+s)
    try:
        r1,_,_,_=bf.run(H,qs,seed=1,mode='V0'); r2,_,_,_=bf.run(H,qs,seed=1,mode=None)
        out.append((n,r1['feasible'],r2['feasible']))
    except Exception as e: out.append((n,'err',type(e).__name__))
print(out)
