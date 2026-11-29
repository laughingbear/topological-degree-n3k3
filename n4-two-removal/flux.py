# Per-arc decomposition of the neighbouring-pair cost:  a_j = sum over arcs k of AΓ'' of t[j][k],  t in {-1,0,1}:
# coordinates of the antipodal arc (-C_k -> -C_{k+1}) in the basis (C_{j-1},C_j,C_{j+1},C_{j+2}); it passes through the
# positive orthant (= Tet_j) at most once; t = sign(det) * (+1 if it enters through a face x_1=0 or x_3=0 (Q_j) and
# leaves through x_0=0 or x_2=0 (Q'_j); -1 for the reverse; 0 otherwise).
# The sign is universal (+), not one per map: referee 2026-11-28, with a written proof (results/topdeg-t2-coldreview-2026-11-28.md, 2.5).
import numpy as np, json, sys, lib
def visit(x,y):
    """segment x->y in R^4: returns (i_in, i_out) of its passage through the open positive orthant, or None.
       i_in = None if it starts inside, i_out = None if it ends inside."""
    lo,hi=0.0,1.0; iin=iout=None
    for i in range(4):
        a,b=x[i],y[i]
        if a>0 and b>0: continue
        if a<=0 and b<=0: return None
        t=a/(a-b)
        if a<0:
            if t>lo: lo,iin=t,i
        else:
            if t<hi: hi,iout=t,i
    return (iin,iout) if lo<hi else None
def tmat(C):
    """T[j,k] = contribution to a_j credited to arc k of AΓ'' (the arc on which the passage through Tet_j ENDS);
       a passage may start on an earlier arc (a vertex of the path inside Tet_j)."""
    V=len(C); T=np.zeros((V,V),int); S=np.zeros(V,int)
    for j in range(V):
        B=C[[(j-1)%V,j,(j+1)%V,(j+2)%V]]; s=np.sign(np.linalg.det(B)); S[j]=s
        Y=-np.linalg.solve(B.T,C.T).T          # rows: coordinates of -C_k in the basis of Tet_j
        Y[(j-1)%V]=[-1,0,0,0]; Y[(j+2)%V]=[0,0,0,-1]      # exact; a zero coordinate takes the sign of the arc's other end
        order=[(j+2+i)%V for i in range(V-2)]   # vertices of Γ'' starting at j+2, ending at j-1; closing chord (j-1 -> j+2)
        arcs=[(order[i],order[(i+1)%(V-2)]) for i in range(V-2)]
        ent=None; pend=[]
        # start at -C_{j+2} = (0,0,0,-1): outside the orthant
        for (p,q) in arcs:
            x=Y[p].copy(); y=Y[q].copy()
            if (x==0).any() and (y==0).any(): continue         # the closing chord: stays in the negative region
            x[x==0]=1e-300*np.sign(y[x==0]); y[y==0]=1e-300*np.sign(x[y==0])
            r=visit(x,y)
            if r is None: continue
            iin,iout=r
            if iin is not None: ent=iin
            if iout is not None:
                T[j,p]+=s*((ent%2)-(iout%2)); ent=None
    return T,S
if __name__=="__main__":
    rng=np.random.default_rng(0); plus=minus=0; n=0
    for V in (9,10,11):
        for l in open(f"maps_{V}.jsonl"):
            r=json.loads(l); C=np.array(r["C"]); u=rng.normal(size=4); D=lib.deg(C,u)
            a=np.array([D-lib.deg(np.delete(C,[j,(j+1)%V],0),u) for j in range(V)])
            T,S=tmat(C); n+=1
            plus+=int((T.sum(1)==a).all()); minus+=int((T.sum(1)==-a).all())
    for V in (8,9,12):
        for it in range(300):
            C=rng.normal(size=(V,4)); u=rng.normal(size=4); D=lib.deg(C,u)
            a=np.array([D-lib.deg(np.delete(C,[j,(j+1)%V],0),u) for j in range(V)]); T,S=tmat(C); n+=1
            plus+=int((T.sum(1)==a).all()); minus+=int((T.sum(1)==-a).all())
    print("maps checked",n,"| a_j = + sign(det) * sum over passages holds on",plus,"(universal sign +; a_j = deg - deg without j,j+1, signed)")
    assert plus==n
