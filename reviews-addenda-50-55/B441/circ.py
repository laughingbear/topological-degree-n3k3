# exact test: do three members (triples of integer rays in R^4) overlap in a circle?
# LP: u_ij in cone(T_i), w12=w23=w31, weight on unshared corners = 1. integer-pivot simplex, Bland.
def lp_feasible(rows,ncol):
    # rows: list of integer lists len ncol+1 (rhs last, >=0). find x>=0. returns (True,x num,den) or (False,dual)
    m=len(rows); n=ncol
    T=[r[:n]+[1 if i==k else 0 for k in range(m)]+[r[n]] for i,r in enumerate(rows)]
    W=n+m
    z=[sum(T[i][c] for i in range(m)) for c in range(W+1)]
    for k in range(m): z[n+k]=0       # reduced gains (artificial cost 1, maximise decrease)
    D=1; basis=[n+i for i in range(m)]
    while True:
        e=-1
        for c in range(n):
            if z[c]>0: e=c;break
        if e<0: break
        l=-1
        for i in range(m):
            a=T[i][e]
            if a>0:
                if l<0: l=i
                else:
                    x=T[i][W]*T[l][e]-T[l][W]*a
                    if x<0 or (x==0 and basis[i]<basis[l]): l=i
        assert l>=0
        p=T[l][e]; R=T[l]
        for i in range(m):
            if i!=l:
                f=T[i][e]; Ti=T[i]
                if f: T[i]=[(p*a-f*b)//D for a,b in zip(Ti,R)]
                elif p!=D: T[i]=[p*a//D for a in Ti]
        f=z[e]; z=[(p*a-f*b)//D for a,b in zip(z,R)]
        D=p; basis[l]=e
    if z[W]==0:
        x=[0]*n
        for i,b in enumerate(basis):
            if b<n: x[b]=T[i][W]
        return True,x,D
    # dual: z[n+k] = -(y_k - ... ) ; y_k = D + z[n+k]
    return False,[D+z[n+k] for k in range(m)],D
PAIRS=[(0,1),(1,2),(2,0)]
def circle(T,ray,check=False):
    """T: three tuples of corner names; ray: dict name->int 4-vector. True if circle."""
    cols=[]
    for s,(i,j) in enumerate(PAIRS):
        for (a,b,sg) in ((i,j,1),(j,i,-1)):
            for p in T[a]:
                r=ray[p]; v=[sg*x for x in r]
                c=[0]*9
                if s==0:   c[0:4]=v
                elif s==1:
                    c[0:4]=[-x for x in v]; c[4:8]=v
                else: c[4:8]=[-x for x in v]
                c[8]=0 if p in T[b] else 1
                cols.append(c)
    rows=[[c[r] for c in cols]+[1 if r==8 else 0] for r in range(9)]
    ok,x,D=lp_feasible(rows,len(cols))
    if check:
        if ok:
            assert all(t>=0 for t in x) and all(sum(a*b for a,b in zip(r[:-1],x))==r[-1]*D for r in rows)
        else: # Farkas: y.col<=0 all, y.rhs>0
            y=x
            assert y[8]>0 and all(sum(y[r]*c[r] for r in range(9))<=0 for c in cols), (y,)
    return ok
