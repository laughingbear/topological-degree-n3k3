# classification: cycles on union C_j modulo lune boundaries (combinatorial, exact over Q)
from fractions import Fraction as F
def rank(rows):
    M=[[F(x) for x in r] for r in rows]; rk=0; ncol=len(M[0]) if M else 0
    for c in range(ncol):
        piv=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]
        for i in range(len(M)):
            if i!=rk and M[i][c]!=0:
                f=M[i][c]/M[rk][c]; M[i]=[a-f*b for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
def solve_unique(cols,t):
    # solve sum c_k cols[k] = t, cols independent
    n=len(cols); m=len(t)
    M=[[F(cols[k][i]) for k in range(n)]+[F(t[i])] for i in range(m)]
    r=0; piv=[]
    for c in range(n):
        p=next((i for i in range(r,m) if M[i][c]!=0),None); assert p is not None
        M[r],M[p]=M[p],M[r]
        for i in range(m):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(r); r+=1
    assert all(M[i][n]==0 for i in range(r,m)), "not in span"
    return [M[i][n]/M[i][i] for i in range(n)]
def run(V):
    A=lambda j,k: 4*(j%V)+(k-1)
    vid=lambda j,s: 2*(j%V)+(0 if s>0 else 1)
    D=[[0]*(4*V) for _ in range(2*V)]
    for j in range(V):
        ends={1:((j,1),(j+1,1)),2:((j+1,1),(j,-1)),3:((j,-1),(j+1,-1)),4:((j+1,-1),(j,1))}
        for k,(u,v) in ends.items(): D[vid(*v)][A(j,k)]+=1; D[vid(*u)][A(j,k)]-=1
    cyc_rank=4*V-rank(D)
    lunes=[]
    for j in range(V):
        sp=[0]*(4*V); sm=[0]*(4*V)
        for k in (4,1): sp[A(j-1,k)]+=1
        for k in (1,2): sp[A(j,k)]+=1
        for k in (2,3): sm[A(j-1,k)]-=1
        for k in (3,4): sm[A(j,k)]-=1
        for vec in (sp,sm): assert all(sum(D[r][i]*vec[i] for i in range(4*V))==0 for r in range(2*V))
        lunes+=[sp,sm]
    rl=rank(lunes)
    G=[0]*(4*V); aG=[0]*(4*V)
    for j in range(V): G[A(j,1)]=1; aG[A(j,3)]=1
    c=solve_unique(lunes,[g-h for g,h in zip(G,aG)]) if rl==2*V else None
    return cyc_rank,rl,c
for V in (5,6,7,8,9,10):
    cr,rl,c=run(V); print(V,"cycle rank",cr,"lune-boundary rank",rl,"quotient rank",cr-rl, "Gamma-aGamma coefficients:",sorted(set(c)) if c else None)
print("--- V even: dependency among lune boundaries")
for V in (6,8):
    A=lambda j,k: 4*(j%V)+(k-1)
    lunes=[]
    for j in range(V):
        sp=[0]*(4*V); sm=[0]*(4*V)
        for k in (4,1): sp[A(j-1,k)]+=1
        for k in (1,2): sp[A(j,k)]+=1
        for k in (2,3): sm[A(j-1,k)]-=1
        for k in (3,4): sm[A(j,k)]-=1
        lunes+=[sp,sm]
    for name,co in [("sum (-1)^j (S+ + S-)",[(-1)**j for j in range(V) for _ in (0,1)]),("sum (-1)^j (S+ - S-)",[(-1)**j*s for j in range(V) for s in (1,-1)])]:
        v=[sum(co[k]*lunes[k][i] for k in range(2*V)) for i in range(4*V)]
        print(V,name,"= 0" if not any(v) else v[:8])
    # Gamma' - aGamma'
    Gp=[0]*(4*V)
    for j in range(V):
        # Gamma' edge j: from (-1)^j p_j to -(-1)^j p_{j+1}: j even -> -I_4(j); j odd -> -I_2(j)
        if j%2==0: Gp[A(j,4)]=-1
        else: Gp[A(j,2)]=-1
    aGp=[0]*(4*V)
    for j in range(V):
        if j%2==0: aGp[A(j,2)]=-1
        else: aGp[A(j,4)]=-1
    print(V,"rank lunes",rank(lunes),"rank lunes+[G'-aG']",rank(lunes+[[a-b for a,b in zip(Gp,aGp)]]))
