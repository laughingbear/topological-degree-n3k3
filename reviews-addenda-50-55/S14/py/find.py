import random,sys,itertools
sys.path.insert(0,'/home/claude/new-ways/second/S14/py')
from shapes import *
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); R=int(sys.argv[3]); 
R2=int(sys.argv[4])
def climb(F,n,it):
    best=(0,None)
    for r in range(it):
        z=[random.randint(-3,3) for _ in range(4)]
        C=[[random.randint(-3,3) for _ in range(4)] for _ in range(n)]
        d=degree(F,C,z)
        if d is None: continue
        d=abs(d); stall=0
        while stall<60:
            i=random.randrange(n); old=C[i]; C[i]=[random.randint(-3,3) for _ in range(4)]
            e=degree(F,C,z)
            if e is not None and abs(e)>=d:
                if abs(e)>d: stall=0
                d=abs(e)
            else: C[i]=old
            stall+=1
        if d>best[0]: best=(d,([list(c) for c in C],z))
    return best
seen={}
for _ in range(R):
    P=[[1]+[random.randint(-R2,R2) for _ in range(4)] for _ in range(n)]
    if not config(P): continue
    F=facets(P)
    if F is None: continue
    N=numbers(P,F)
    if not N['hall']: continue
    k=tuple(sorted(N.items()))
    if k in seen: continue
    b=climb(F,n,25); seen[k]=b[0]
    print(N,'deg',b[0],'slack',[r//f for f,r in bounds(N)],P,b[1],flush=True)
