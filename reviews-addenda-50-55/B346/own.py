from fractions import Fraction as F
import random, sys, math
from itertools import combinations
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def solve(rows,rhs):
    n=len(rows[0]);M=[[F(c) for c in r]+[F(b)] for r,b in zip(rows,rhs)];r=0;piv=[]
    for c in range(n):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r];d=M[r][c];M[r]=[u/d for u in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c];M[i]=[u-f*w for u,w in zip(M[i],M[r])]
        piv.append(c);r+=1
    return M,piv
def null(rows):
    M,piv=solve(rows,[0]*len(rows));n=len(rows[0]);out=[]
    for c in range(n):
        if c in piv: continue
        v=[F(0)]*n;v[c]=F(1)
        for i,p in enumerate(piv): v[p]=-M[i][c]
        out.append(v)
    return out
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
W=(0,1,4);Q=(2,3)   # W = span(e1,e2,e5); quotient coordinates 3,4
def facecone(V,tr):
    N=null([V[i] for i in tr])
    if len(N)!=2: return None
    lo=hi=None
    for i,v in enumerate(V):
        if i in tr: continue
        c=(dot(N[0],v),dot(N[1],v))
        if c==(0,0): return None
        if lo is None: lo=hi=c;continue
        a,b=cr(lo,c),cr(c,hi)
        if lo==hi or cr(lo,hi)==0:
            if a==0:
                if dot(lo,c)<0: return None
            elif a>0: hi=c
            else: lo=c
        elif a>=0 and b>=0: pass
        elif a>=0 and b<0:
            hi=c
            if a==0: return None
        elif a<0 and b>=0:
            lo=c
            if b==0: return None
        else: return None
    r=[(hi[1],-hi[0]),(-lo[1],lo[0])]
    return [[s*a+t*b for a,b in zip(*N)] for s,t in r]
INF=float('inf')
def test(X,Z,rng,name,known=None):
    V=[list(map(F,v)) for v in X+Z];nx=len(X);m=len(Z);faces={}
    if any(cr(a[2:4],b[2:4])==0 for a,b in combinations(Z,2)): print(name,'parallel images, skipped');return
    for x in range(nx):
        o=[i for i in range(nx) if i!=x][:2]
        for z in combinations(range(nx,nx+m),2):
            c=facecone(V,(x,)+z)
            if c is None: continue
            iv=[]
            for y in c:
                d,e=dot(y,V[o[0]]),dot(y,V[o[1]]); assert d>=0 and e>=0
                iv.append(e/d if d else INF)
            iv.sort(); assert iv[0]<iv[1],(iv,nx,m,x,z,[tuple(map(str,v)) for v in V])
            faces[(x,)+z]=(iv,o)
    def pierce(T):
        L=0;res=[]
        for x in range(nx):
            S=[t for t in T if t[0]==x]
            while S:
                R=min(faces[t][0][1] for t in S);hit=[t for t in S if faces[t][0][0]<R]
                lm=max(faces[t][0][0] for t in hit);pt=(lm+R)/2 if R!=INF else lm+1
                res.append((x,pt,hit));L+=1;S=[t for t in S if t not in hit]
        return L,res
    def reaches(T):
        L,res=pierce(T);
        for x,pt,hit in res:
            tot=0;o=faces[hit[0]][1]; used={}
            for t in hit:
                rows=[V[x],V[o[0]],V[o[1]],V[t[1]],V[t[2]]]
                M,p=solve(rows,[0,1,pt,0,0]);assert len(p)==5
                y=[M[i][5] for i in range(5)]
                assert all(dot(y,V[i])>0 for i in range(len(V)) if i not in t)
                a,b=[[V[i][q] for q in Q] for i in t[1:]]
                if cr(a,b)<0:a,b=b,a
                assert cr(a,b)>0
                for i in range(nx,nx+m):
                    z=[V[i][q] for q in Q]
                    if cr(a,z)>0 and cr(z,b)>0:
                        tot+=1; assert i not in used; used[i]=t
            assert tot<=m
        return L
    pairs={}
    for t in faces: pairs.setdefault(t[1:],[]).append(t)
    best=0;ln=[]
    for k in range(6):
        if k==5 and known is None: break
        if k==0: T=[rng.choice(v) for v in pairs.values()]
        elif k<5:
            # few hubs, all their faces; greedy: prefer hubs with cheap levels
            sub=rng.sample(range(nx),max(1,nx*k//5)); T=[]
            for v in pairs.values():
                w=[t for t in v if t[0] in sub]
                if w:T.append(min(w,key=lambda t:sub.index(t[0])))
        else: T=known; assert all(t in faces for t in T)
        if not T: continue
        L=reaches(T);B=2*m*math.sqrt(L)+m;assert len(T)<=B
        ln.append((len(T),L));best=max(best,len(T)/B)
    print(name,'m',m,'X',nx,'faces',len(faces),'(T,L)',ln,'max T/bound %.3f'%best,flush=True)
def family(a,k):
    e=F(1,4*a+1);P=[(F(1,2*i),F(0),F(i,2)) for i in range(1,a+1)]
    Qq=[(F(-1),-2*e*e*j,e*e*j*j) for j in range(1,a+1)]
    d=(F(1),-1/e**2);mu=F(1)
    def B(r): return ((-2*r*d[0]+mu,d[0]),(-2*r*d[1],d[1]))  # matrix of B_r
    ap=lambda M,u:(M[0][0]*u[0]+M[0][1]*u[1],M[1][0]*u[0]+M[1][1]*u[1])
    while not all(dot(c[:2],ap(B(r),(s-r,s*s-r*r)))>0 for c in P+Qq for r in range(k) for s in range(k) if r!=s): mu/=2
    R=F(1)
    while True:
        def cop(c,r):
            M=B(r);g=(R*(c[0]*M[0][0]+c[1]*M[1][0]),R*(c[0]*M[0][1]+c[1]*M[1][1]))
            return (g[0],g[1],c[2]-g[0]*r-g[1]*r*r)
        PP=[cop(c,r) for r in range(k) for c in P];QQ=[cop(c,r) for r in range(k) for c in Qq]
        H=[(1/(2*(i+e*j)),(i+e*j)/2) for i in range(1,a+1) for j in range(1,a+1)]
        ok=True;mem=[]
        for r in range(k):
            M=B(r);D=M[0][0]*M[1][1]-M[0][1]*M[1][0]
            for i in range(1,a+1):
                for j in range(1,a+1):
                    u=(F(i*i)+2*i*e*j,F(j))
                    w=((M[1][1]*u[0]-M[0][1]*u[1])/D/R+r,(-M[1][0]*u[0]+M[0][0]*u[1])/D/R+r*r,F(1))
                    pi,qi,x=r*a+i-1,r*a+j-1,(i-1)*a+j-1
                    f=dot(PP[pi],w);g=dot(QQ[qi],w)
                    ok&=all(dot(p,w)>f for l,p in enumerate(PP) if l!=pi) and all(dot(p,w)>g for l,p in enumerate(QQ) if l!=qi)
                    assert f==i+e*j
                    ok&=all((f+t*g-h==0) if l==x else f+t*g-h<0 for l,(t,h) in enumerate(H))
                    mem.append((pi,qi,x))
        if ok: break
        R*=4
    for s in ((0,1),(0,2),(1,2)): assert len({(m_[s[0]],m_[s[1]]) for m_ in mem})==len(mem)
    return PP,QQ,H,mem,mu,R
def tofive(PP,QQ,H):
    return [[1,t,0,0,h] for t,h in H],[[1,0,*p] for p in PP]+[[0,1,*q] for q in QQ]
def move(X,Z,rng,eps):   # X inside W, Z anywhere
    return [[c+eps*rng.randint(-99,99) if i in W else c for i,c in enumerate(v)] for v in X],[[c+eps*rng.randint(-99,99) for c in v] for v in Z]
def moved_ok(X,Z,mem,levels,nP):
    # same level at x for all its faces, after the move
    V=X+Z;nx=len(X)
    for p,q,x in mem:
        r=null([[X[x][i] for i in W]]) # pencil at new x: project old level on it
        old=levels[x]; xw=[X[x][i] for i in W]; s=dot(old,xw)/dot(xw,xw); rho=[o-s*c for o,c in zip(old,xw)]
        a,b=Z[p],Z[nP+q]
        M,pv=solve([[a[2],a[3]],[b[2],b[3]]],[-dot(rho,[c[i] for i in W]) for c in(a,b)])
        if len(pv)<2:return False
        y=[rho[0],rho[1],M[0][2],M[1][2],rho[2]]
        T=(x,nx+p,nx+nP+q)
        if not all((dot(y,v)==0) if i in T else dot(y,v)>0 for i,v in enumerate(V)): return False
    return True
if __name__=='__main__':
    rng=random.Random(346)
    for a,k in [(1,1),(2,2),(3,3),(4,4),(2,1),(1,4),(2,7),(3,1)]:
        PP,QQ,H,mem,mu,R=family(a,k)
        X,Z=tofive(PP,QQ,H);X=[list(map(F,v)) for v in X];Z=[list(map(F,v)) for v in Z]
        lev={}
        for p,q,x in mem:
            t,h=H[x];T=1/(2*t);lev[x]=(-T,T*T,F(1))
        assert moved_ok(X,Z,mem,lev,len(PP))
        eps=F(1,1000)
        while True:
            X2,Z2=move(X,Z,rng,eps)
            if moved_ok(X2,Z2,mem,lev,len(PP)): break
            eps/=8
        gp='n/a'
        if a<=2 and k<=2:
            V=X2+Z2;nx=len(X)
            gp=all(len(solve([V[i] for i in s],[0]*5)[1])==5 for s in combinations(range(len(V)),5) if sum(i<nx for i in s)<=3)
        print('FAMILY a',a,'k',k,'members',len(mem),'sizes',len(PP),len(QQ),len(H),'mu',mu,'R',R,'pairs ok; moved: faces survive with ONE level per x, eps',float(eps),'gen.pos',gp,flush=True)
        if a>=2 and a*k<=9:
            nx=len(X);kn=[(x,nx+p,nx+len(PP)+q) for p,q,x in mem]
            test(X2,Z2,rng,'  moved family, all faces:',kn)
    for s in range(160):
        nx,m=rng.randint(3,9),rng.randint(4,13);kd=s%4
        g=lambda:F(rng.randint(-999,999),97)
        if kd==0: # lifted points of R^3, X on a line
            X=[[1,u,0,0,u*u] for u in (g() for _ in range(nx))];Z=[]
            for _ in range(m):
                u,v,w=g(),g()/3,g()/3;Z.append([1,u,v,w,u*u+v*v+w*w])
        elif kd==1: # Z on circle round the line (all z see all x)
            X=[[1,u,0,0,u*u] for u in (g()/50 for _ in range(nx))];Z=[]
            for _ in range(m):
                t=g()/4;u=g()/60;c,d=(1-t*t)/(1+t*t),2*t/(1+t*t);Z.append([1,u,c,d,u*u+1+g()/2000])
        elif kd==2: # (PP) form, tangent planes of concave functions with random bumps
            X=[[1,1/(2*T),0,0,T/2] for T in (abs(g())/3+F(1,3) for _ in range(nx))];Z=[]
            for i in range(m):
                a_,b_=g()/4,g()/4
                c=-(a_*a_+b_*b_)/2+g()/9; Z.append(([1,0] if i%2 else [0,1])+[a_,b_,-c])
        else:
            X=[[1,g(),0,0,g()] for _ in range(nx)];Z=[[1,g(),g(),g(),g()] for _ in range(m)]
        if len(set(map(tuple,X)))<nx: print('random: repeated hub vector, skipped');continue
        test(X,Z,rng,'random kind %d'%kd)
