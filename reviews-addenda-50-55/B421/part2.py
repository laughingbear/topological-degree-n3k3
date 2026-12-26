from fractions import Fraction as F
lam=[2,3,4,9,11]; H=[F(1,12),F(2,3),F(1),F(17),F(9,2)]
B={1:0,2:3,3:4,4:1}
Y={1:(0,3799,-4360,11,550),2:(266,19215,-27830,0,8349),3:(1111,73,-1850,666,0),4:(897050554,0,-1729567096,800496675,32019867)}
def P(l,n): return F(l)**n
def pts(m,h=H,B=B):
    p={('b',j):[F(int(i==B[j])) for i in range(5)] for j in B}
    for k in range(1,m+1): p['c',k]=[P(l,k) for l in lam]
    for i in range(1-m,4): p['a',i]=[h[r]*P(lam[r],-i) for r in range(5)]
    return p
def rref(M):
    M=[r[:] for r in M]; piv=[]
    for c in range(len(M[0])):
        rk=len(piv)
        q=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if q is None: continue
        M[rk],M[q]=M[q],M[rk]; d=M[rk][c]; M[rk]=[a/d for a in M[rk]]
        for i in range(len(M)):
            if i!=rk: f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[rk])]
        piv.append(c)
        if len(piv)==len(M): break
    return M,piv
def face(T,O):
    # T independent; images of O in R^5/span T = R^2 must be nonzero and in an open half plane
    M,piv=rref(T)
    if len(piv)<3: return False
    fr=[c for c in range(5) if c not in piv]
    I=[tuple(v[c]-sum(v[piv[i]]*M[i][c] for i in range(3)) for c in fr) for v in O]
    if (0,0) in I: return False
    cr=lambda u,v:u[0]*v[1]-u[1]*v[0]
    # open half plane iff some image u has all others v with cr>0, or cr=0 and same direction
    return any(all(cr(u,v)>0 or (cr(u,v)==0 and u[0]*v[0]+u[1]*v[1]>0) for v in I) for u in I)
def run(m,h=H,B=B):
    p=pts(m,h,B); ok=0
    for j in B:
        for k in range(1,m+1):
            T=[('a',j-k),('b',j),('c',k)]
            ok+=face([p[t] for t in T],[p[q] for q in p if q not in T])
    return ok,4*m,len(p)
if __name__=="__main__":
    for j in Y:
        y=Y[j]; f=lambda t:sum(y[l]*P(lam[l],t) for l in range(5)); q=lambda s:sum(y[l]*H[l]*P(lam[l],-j-s) for l in range(5))
        sg=[(x>0)-(x<0) for x in y if x]; ch=sum(a!=b for a,b in zip(sg,sg[1:]))
        others=all(y[B[i]]>0 for i in B if i!=j) and y[B[j]]==0
        rk=len(rref([[F(int(i==B[j])) for i in range(5)],[F(1)]*5,[H[r]*P(lam[r],-j) for r in range(5)]])[1])
        print(j,'f0',f(0),'q0',q(0),'f+-1',float(f(1)),float(f(-1)),'q+-1',float(q(1)),float(q(-1)),'changes',ch,'b',others,'rank',rk)
    for m in (1,2,5,30):
        p=pts(m); bad=0; nev=[]
        s={q:0 for q in p}
        for j in Y:
            for k in range(1,m+1):
                y=[Y[j][r]*P(lam[r],-k) for r in range(5)]
                for q,v in p.items():
                    z=sum(a*b for a,b in zip(y,v)); inn=q in(('a',j-k),('b',j),('c',k)); bad+= (z!=0) if inn else (z<=0); s[q]+=z
        print('functionals m',m,'bad',bad,'pts',len(p),2*m+7,'points where the sum of all y is 0:',[q for q in s if s[q]==0])
    for m in list(range(1,25))+[40]:
        r=run(m); assert r[0]==r[1] and r[2]==2*m+7,(m,r)
    print('geometric m=1..24,40 all faces')
    h=H[:]; h[3]=F(1); print('h3=1 m=8',run(8,h)); print('swap rows 2,3 m=8',run(8,H,{1:0,2:4,3:3,4:1}))
