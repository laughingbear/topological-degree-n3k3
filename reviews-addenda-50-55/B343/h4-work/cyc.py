# j-edge vectors of the planar sets X_ab of the cyclic shape (exact, combinatorial rule)
import sys
from itertools import combinations
def cyc_edge_vec(V,a,b):
    N=V-2; J=(N-2)//2
    E=[0]*(J+1)
    others=[t for t in range(V) if t not in (a,b)]
    for c,d in combinations(others,2):
        t=sorted([a,b,c,d])
        s=(t[1]-t[0]-1)+(t[3]-t[2]-1)
        j=min(s,V-4-s); E[j]+=1
    return E
if __name__=="__main__":
    V=int(sys.argv[1])
    tot=None
    for g in range(0,V//2):
        v=cyc_edge_vec(V,0,g+1)
        print("gap",g,"hull",v[0],v[:8])
