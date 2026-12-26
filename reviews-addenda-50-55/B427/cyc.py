from itertools import combinations
from collections import Counter
import random
def cyc(V):
    N=Counter()
    for c in combinations(range(V),4):
        g=[c[0]+V-1-c[3], c[1]-c[0]-1,c[2]-c[1]-1,c[3]-c[2]-1]
        a=g[0]+g[2]; N[min(a,V-4-a)]+=1
    return [N[j] for j in range((V-4)//2+1)]
if __name__=="__main__":
    for V in (15,19,21,25,31,41):
        N=cyc(V); T=[6*x/V for x in N]; m=(V-1)//2
        print(V,T,[round(t/m,2) for t in T], sum(T)==m*(V-2)*(V-3)//2)
    # 3D convex position: j-facet counts forced?
    def det(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    for t in range(5):
        P=[]
        while len(P)<14:
            x,y=random.randint(-10**4,10**4),random.randint(-10**4,10**4); P.append((x,y,x*x+y*y))  # paraboloid: convex position
        C=Counter()
        for a,b,c in combinations(P,3):
            s=sum(det([p-q for p,q in zip(b,a)],[p-q for p,q in zip(c,a)],[p-q for p,q in zip(d,a)])>0 for d in P if d not in(a,b,c)); C[min(s,11-s)]+=1
        print("3D convex pos n=14",sorted(C.items()))
    print("cyclic V=15 per corner 4N/15",[4*x/15 for x in cyc(15)])
