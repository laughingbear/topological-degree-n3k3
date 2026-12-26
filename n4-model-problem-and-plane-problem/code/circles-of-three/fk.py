from core import *
import sympy as sp
def rows(C,m1,m2,m3,lab):
    # variables u0..3,w0..3 ; each constraint as linear form >=0 (or >0)
    P=lambda j:[C.b[j],-C.be[j],0,0]; Qk=lambda k:[0,C.g[k],0,C.c[k]]
    Z=[0,0,1,0]; X=lambda t:[-t,0,0,1]
    sub=lambda a,b:[F(x)-F(y) for x,y in zip(a,b)]
    R=[]
    for l in lab:
        if l in('x12','x23'): f=[F(1),0,0,0]; f=[F(v) for v in f]; tag=l[1:]
        else:
            tag,n=l.split(':');a,b={'12':(m1,m2),'23':(m2,m3),'13':(m1,m3)}[tag]
            f={'P1<=z':sub(Z,P(a[1])),'z<=P2':sub(P(b[1]),Z),'Q2<=z':sub(Z,Qk(b[2])),'z<=Q1':sub(Qk(a[2]),Z),'t1x<=c':X(C.t[a[0]]),'c<=t2x':[-F(v) for v in X(C.t[b[0]])]}[n]
        z=[F(0)]*4
        R.append(f+z if tag=='12' else z+f if tag=='23' else f+f)
    return R
def farkas(R):
    M=sp.Matrix([[sp.Rational(v.numerator,v.denominator) for v in r] for r in R]).T
    N=M.nullspace(); return N
if __name__=='__main__':
    tr=((2,2,3),(3,0,0),(3,2,2))
    for fn in sorted(glob.glob('s44_*.txt')):
        d,mem=load(fn,4,4,1);C=Conf(d)
        if not(before(C,tr[0],tr[1]) and before(C,tr[1],tr[2])): continue
        c=core(C,*tr); N=farkas(rows(C,*tr,c)); print(fn,len(N)); 
        for a,b in zip(c,N[0]/max(abs(x) for x in N[0])): print('   ',a,sp.N(b,4))
        p=lambda j:(-C.be[j]/C.b[j],1/C.b[j]); q=lambda k:(C.g[k]/C.c[k],1/C.c[k])
        def solve(a,b): # w: w.a=1? returns w with w.a=ra,w.b=rb
            D=a[0]*b[1]-a[1]*b[0]; return ((b[1]-a[1])/D,(a[0]-b[0])/D)
        def Tp(j,k,l): w=solve(q(k),q(l)); v=w[0]*p(j)[0]+w[1]*p(j)[1]; return float(1/v)
        def Tq(k,i,j): w=solve(p(i),p(j)); return float(w[0]*q(k)[0]+w[1]*q(k)[1])
        print('   t',[float(x) for x in C.t]);print("   T'q0(p2p0)",Tq(0,2,0),"T'q2(p2p0)",Tq(2,2,0),"T'q3(p2p0)",Tq(3,2,0),'Tp0(q0q2)',Tp(0,0,2),'Tp0(q0q3)',Tp(0,0,3),'Tp2(q0q2)',Tp(2,0,2),'Tp2(q0,q3)',Tp(2,0,3),'Tp2(q2q3)',Tp(2,2,3),'Tp0(q2q3)',Tp(0,2,3))
