from homog import *
def add_circles(H,mem,P=None,extra=None):
    """viewpoint circles: grid point p outside; R(i,j,p) <= p = x_i - z_j ; forbid R12,R23,R31. aux vars appended to H.names"""
    import itertools as I
    R={};n=len(H.pts);P=range(n) if P is None else P
    def rv(i,j,p):
        if (i,j,p) in R: return R[i,j,p]
        Ti,Tj=mem[i],mem[j]
        H.names.append(('R',i,j,p));v=len(H.names)-1;R[i,j,p]=v
        U=sorted(set(Ti)|set(Tj));sh=set(Ti)&set(Tj)
        for four in I.combinations(U,4):
            f=four+(p,); l=H.circuit(f)
            # p + sum(neg in Tj)= sum(pos in Ti): sign p '-', Ti '+', Tj '-'; shared: either sign
            pat=[(-x if f[q]==p else x if f[q] in Ti else -x) for q,x in enumerate(l) if f[q] not in sh]
            for s in (1,-1): H.add([-s*x for x in pat]+[v])
        return v
    for i,j,k in I.combinations(range(len(mem)),3):
        S=set(mem[i])|set(mem[j])|set(mem[k])
        for p in P:
            if p in S: continue
            for o in ((i,j,k),(i,k,j)):
                H.add([-rv(o[0],o[1],p),-rv(o[1],o[2],p),-rv(o[2],o[0],p)])
    return R
def evaluate(H,vec,exact=True):
    """truth values from real vectors (index aligned with H.pts); returns violated clauses (aux vars set minimal) and homogeneity conflicts"""
    import sympy
    def det(M):
        # fraction-free determinant
        M=[list(r) for r in M];n=len(M);s=1;prev=1
        for k in range(n-1):
            if M[k][k]==0:
                for i in range(k+1,n):
                    if M[i][k]!=0: M[k],M[i]=M[i],M[k];s=-s;break
                else: return 0
            for i in range(k+1,n):
                for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
            prev=M[k][k]
        return s*M[-1][-1]
    val={};conf=0;zero=0
    for key,l in list(H.cache.items()):
        d=det([vec[i] for i in key])
        if d==0: zero+=1;continue
        t=(d>0)==(l>0)
        if val.setdefault(abs(l),t)!=t: conf+=1
    aux={i for i in range(1,len(H.names)) if H.names[i][0]=='R'}
    for a in aux: val[a]=False
    main=[c for c in H.clauses if any(abs(l) in aux for l in c)]
    for c in main:
        pos=[l for l in c if l>0 and l in aux]
        if pos and all(not((l>0)==val.get(abs(l),None)) for l in c if abs(l) not in aux and abs(l) in val): val[pos[0]]=True
    bad=[c for c in H.clauses if all(abs(l) in val for l in c) and not any((l>0)==val[abs(l)] for l in c)]
    return dict(conflicts=conf,zero=zero,bad_circle=sum(any(abs(l) in aux for l in c) for c in bad),bad_other=sum(not any(abs(l) in aux for l in c) for c in bad)),bad,val
