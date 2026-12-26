import z3, itertools as it
T=[[(2,1,0),(-4,2,0),(2,4,-1)],[(3,-3,0),(3,-4,0),(-4,1,-3)],[(-3,-3,-3),(3,-2,4),(1,-3,0)],[(-3,4,-3),(-1,3,-2),(-2,-3,2)]]
def h(ts):
    S=z3.Solver(); P=[p for t in ts for p in t]; H={p:z3.Real('h%s'%str(p)) for p in P}
    for i,t in enumerate(ts):
        y=[z3.Real('y%d%d'%(i,j)) for j in range(4)]
        for p in P:
            v=y[0]+sum(y[j+1]*p[j] for j in range(3)); S.add(v==H[p] if p in t else v<H[p])
    return str(S.check())
print('all four',h(T)); print('threes',[h(list(c)) for c in it.combinations(T,3)]); print('pairs',[h(list(c)) for c in it.combinations(T,2)])
