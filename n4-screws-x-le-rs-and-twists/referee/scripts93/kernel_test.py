# Theorem B+: independent certification that AP misses the closed triangle Delta_1=cone(p0,p1,p2), P=P(V;rho-1,rho),
# V even, 2<=rho<=n/2.  mpmath.iv from vertex coordinates (no use of the D formula):
#  3<=m<=V-2: kernel of [p_m,p_{m+1},p0,p1,p2] via signed 4x4 cofactors; certified components of strictly opposite sign
#  m in {V-1,0,1,2}: certified det of 4 consecutive vertices != 0.
# Also certifies sign of det[p0,p1,pm,pm+1], det[p0,p2,pm,pm+1], det[p1,p2,pm,pm+1] (the three minors) and records min.
import sys, time
from mpmath import iv, mpf
iv.dps=30
Vmax=int(sys.argv[1]) if len(sys.argv)>1 else 120
def det4(a,b,c,d):
    m01=c[0]*d[1]-c[1]*d[0]; m02=c[0]*d[2]-c[2]*d[0]; m03=c[0]*d[3]-c[3]*d[0]
    m12=c[1]*d[2]-c[2]*d[1]; m13=c[1]*d[3]-c[3]*d[1]; m23=c[2]*d[3]-c[3]*d[2]
    a01=a[0]*b[1]-a[1]*b[0]; a02=a[0]*b[2]-a[2]*b[0]; a03=a[0]*b[3]-a[3]*b[0]
    a12=a[1]*b[2]-a[2]*b[1]; a13=a[1]*b[3]-a[3]*b[1]; a23=a[2]*b[3]-a[3]*b[2]
    return a01*m23 - a02*m13 + a03*m12 + a12*m03 - a13*m02 + a23*m01
def pos(x): return x.a>0
def neg(x): return x.b<0
t0=time.time(); ncase=0; nfail=0; minors_bad=0; mins={'D01':(9,),'D02':(9,),'D12':(9,)}
for V in range(8,Vmax+1,2):
    n=V//2
    for rho in range(2,n//2+1):
        a,b=rho-1,rho
        P=[]
        for t in range(V):
            u=iv.pi*mpf((2*a*t)%(2*V))/V; w=iv.pi*mpf((2*b*t)%(2*V))/V
            P.append((iv.cos(u),iv.sin(u),iv.cos(w),iv.sin(w)))
        ncase+=1; ok=True
        for m in range(3,V-1):
            cols=[P[m],P[(m+1)%V],P[0],P[1],P[2]]
            k=[(-1)**i*det4(*[cols[j] for j in range(5) if j!=i]) for i in range(5)]
            if not (any(pos(x) for x in k) and any(neg(x) for x in k)): ok=False; print('KERNEL NOT CERTIFIED',V,rho,m,k)
            for name,(i,j) in (('D01',(0,1)),('D02',(0,2)),('D12',(1,2))):
                d=det4(P[i],P[j],P[m],P[(m+1)%V])/2   # = D (unnormalised det = 2D)
                if not pos(d): minors_bad+=1; print('MINOR not positive',name,V,rho,m,d)
                if float(d.a)<mins[name][0]: mins[name]=(float(d.a),V,rho,m)
        for m in (V-1,0,1,2):
            s=min(m,(m+V-1)%V) if m!=V-1 else V-1
            idx=[(V-1)%V,0,1,2] if m in (V-1,0,1) else [0,1,2,3]
            d=det4(*[P[i] for i in idx])
            if not (pos(d) or neg(d)): ok=False; print('CONSEC not certified',V,rho,m)
        if not ok: nfail+=1
print('V=8..%d even, 2<=rho<=n/2: %d (V,rho) cases, kernel/consecutive failures %d, minors not certified positive %d'%(Vmax,ncase,nfail,minors_bad))
print('smallest certified lower bounds of D (= unnormalised det/2):',mins)
print('time %.0fs'%(time.time()-t0))
