from homog import *
def heights(vecs,T):  # exact: common heights for three triangles (index triples) with integer vectors
    s=z3.Solver();y=[[z3.Real(f'y{i}{c}') for c in range(4)] for i in range(3)]
    for i,j in I.permutations(range(3),2):
        for p in T[i]:
            m=max(abs(x) for x in vecs[p]);e=z3.Sum([z3.RealVal(vecs[p][c])/z3.RealVal(m)*(y[i][c]-y[j][c]) for c in range(4)])
            if p in T[j]: 
                if i<j: s.add(e==0)
            else: s.add(e>0)
    return s.check()==z3.sat
_t={}
def lift(sgn,T,core=False):
    """sgn(4-tuple of point ids)->+-1 ; does a rank 5 oriented matroid lift exist with T1,T2,T3 lower faces of their union?"""
    U=sorted(set(T[0])|set(T[1])|set(T[2]));n=len(U);loc=[tuple(U.index(p) for p in t) for t in T]
    pts=[('p',(i,)) for i in range(n)]+[('z',(0,))]; e=n
    key=(n,tuple(loc))
    if key not in _t:
        H=Homog(pts,1,(),(),5,False);H.GP()
        for t in loc:
            H.face(t)
            # lower side: contraction at t rank 2: e lies on the same open half plane as others => handled by face() including e
        _t[key]=H
    H=_t[key]
    s=z3.SolverFor("QF_FD");V=[None]+[z3.Bool(f'x{i}') for i in range(1,len(H.names))]
    L=lambda l:V[l] if l>0 else z3.Not(V[-l])
    if not hasattr(H,'z'): H.z=[z3.Or([L(l) for l in c]) for c in H.clauses]
    s.add(H.z)
    A={}
    for f in I.combinations(range(n),4):
        l=H.chi(f+(e,)); 
        b=sgn(tuple(U[i] for i in f))
        lit=L(l) if b>0 else L(-l)
        A[str(lit)]=(f,b); s.add(lit)
    return s.check()==z3.sat
