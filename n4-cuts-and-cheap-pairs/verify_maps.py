# Exact (rational arithmetic) evaluation of every integer map in data/maps.json:
# all 4x4 minors nonzero; degree at two integer u; the V neighbouring-pair costs a_j = deg(C) - deg(C without j, j+1);
# number of cheap pairs (a_j <= b, b = floor((V-3)/2)); largest number of polygon edges cut by a hyperplane through 0.
import json, itertools, sys, oexact
maps=json.load(open(sys.argv[1] if len(sys.argv)>1 else "../data/maps.json"))
for name,C in maps.items():
    V=len(C); b=(V-3)//2
    assert all(oexact.det([C[a] for a in S])!=0 for S in itertools.combinations(range(V),4)), name
    res=[]
    for u in ([3,-7,11,5],[-13,2,9,-4]):
        D=oexact.degree(C,u); s=1 if D>=0 else -1
        res.append((abs(D),[s*(D-oexact.degree([C[x] for x in range(V) if x not in (j,(j+1)%V)],u)) for j in range(V)]))
    assert res[0]==res[1], name
    d,a=res[0]
    print(f"{name}: V = {V}, b = {b}, degree {d}, costs {a}, sum {sum(a)} (S' limit {V*(b+1)-1}), cheap pairs {sum(x<=b for x in a)}, max edges cut {oexact.cuts(C)}",flush=True)
