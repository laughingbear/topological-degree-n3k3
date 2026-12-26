from sympy import symbols,Rational as Q,Poly,Matrix,expand
from R import BASE
s,a,b,c=Q(2494,10000),Q(756,10000),Q(-135,10000),Q(-290,10000)   # q: f(t+s)+a f''+b f'''+c f''''
def row(lab,par):   # lab may be polynomial, par its parity
    y=(lab-par)/Q(2)+(s if par else 0); A,B,C=(a,b,c) if par else (0,0,0)
    return [Q(1),y,y**2+2*A,y**3+6*A*y+6*B,y**4+12*A*y**2+24*B*y+24*C]
def D(labs,pars):
    n=len(labs); return expand(Matrix([row(l,p)[:n] for l,p in zip(labs,pars)]).det(method='berkowitz'))
u,w=symbols('u w'); mx=[0]
def pos1(p,v,sh=0):
    P=Poly(p,v)
    while not(all(x>=0 for x in P.all_coeffs()) and P.eval(0)>0):
        if P.eval(0)<=0: return False
        P=Poly(P.as_expr().subs(v,v+1),v); sh+=1
        if sh>400: return False
    mx[0]=max(mx[0],sh); return True
def pos2(p,n=0):
    while True:
        P=Poly(p,u,w)
        if all(x>=0 for x in P.coeffs()) and P.eval((0,0))>0: mx[0]=max(mx[0],n); return True
        if not pos1(expand(p.subs(u,0)),w) or not pos1(expand(p.subs(w,0)),u): return False
        p=expand(p.subs({u:u+1,w:w+1},simultaneous=True)); n+=1
        if n>300: return False
def facet_ok(f):
    """fixed facet f (ints): sign of 4-det nonzero, 5-det with any other label l same sign"""
    f=sorted(f);pr=[x%2 for x in f]; e=D([Q(x) for x in f],pr); 
    if e==0: return False
    sg=1 if e>0 else -1
    for l in range(f[0]-2,f[-1]+3):
        if l not in f and sg*D([Q(x) for x in f+[l]],pr+[l%2])<=0: return False
    for q in(0,1):
        for d in(1,-1):
            l0=(f[-1]+3 if d>0 else f[0]-3); l0+= d*((l0-q)%2)
            if not pos1(sg*D([Q(x) for x in f]+[l0+d*2*u],pr+[q]),u): return False
    return True
# rule labels shifted by 1 (label odd = q)
n,o=BASE(-9)
new=[tuple(x+1 for x in f) for f in n]; 
def cls(f):
    r=[]
    for x in f:
        z=x-x%2; r.append(tuple(sorted(y-z for y in f)))
    return min(r)
rem={cls([x+1 for x in f]) for f in o}
print('new facets',[facet_ok(f) for f in new])
G=10; bad=[]; cnt=0
for A in(0,1):
    for g in range(2,G+2):
        f=(A,A+1,A+g,A+g+1); ok=facet_ok(f); r=cls(f) in rem; cnt+=1
        if ok==r: bad.append((f,ok,r))
print('near cyclic facets',cnt,'mismatch',bad)
res=[]
for A in(0,1):
    # (b) far pairs: 3-cluster and 2-cluster
    res.append(D([Q(A),Q(A+1)],[A,1-A])>0)
    f=[A,A+1]
    for l in range(-6,9):
        if l not in f: res.append(D([Q(A),Q(A+1),Q(l)],[A,1-A,l%2])>0)
    for q in(0,1):
        res.append(pos1(D([Q(A),Q(A+1),8+q+2*u],[A,1-A,q]),u)); res.append(pos1(D([Q(A),Q(A+1),-6+q-2*u],[A,1-A,q]),u))
print('pairs/3-clusters',all(res),len(res))
res=[]
for A in(0,1):
  for g0 in(G+2,G+3):           # all gaps >= 12
    j=A+g0+2*u; pj=(A+g0)%2; F=[Q(A),Q(A+1),j,j+1]; pf=[A,1-A,pj,1-pj]
    res.append(('W4',pos1(D(F,pf),u)))
    for q in(0,1):
        r0=2+((A+g0+2+q)%2); res.append(('right',A,g0,q,pos2(D(F+[j+r0+2*w],pf+[q]))))
        l0=A-1-((A-1-q)%2); res.append(('left',A,g0,q,pos2(D(F+[l0-2*w],pf+[q]))))
        # middle: l=A+2+..+2w , j=l+t+2u with j>l : reparametrise, gap>=12 by finite exclusion handled: all j>l with gap any even u,w>=0 shifted
        l1=A+2+((A+q)%2)
        # sum split: w=0..5 strips with gap>=12, then w>=6
        for w0 in range(7):
            l=l1+2*w0+(2*w if w0==6 else 0)
            jj=j if w0<6 else None
            if w0<6:
                if l1+2*w0<A+g0: res.append(('mid strip',pos1(D(F+[Q(l)],pf+[q]),u)))
                else:
                    res.append(('mid strip',pos1(D([Q(A),Q(A+1),j+2*((l1+2*w0-A-g0)//2+1),j+2*((l1+2*w0-A-g0)//2+1)+1,Q(l)],pf+[q]),u)))
            else:
                e=1 if (pj!=q) else 2
                J=l+e+2*u
                res.append(('mid',A,g0,q,pos2(D([Q(A),Q(A+1),J,J+1,l],pf+[q]))))
print('far families',all(r[-1] for r in res),len(res),[r for r in res if not r[-1]]); print('max shift used',mx)
