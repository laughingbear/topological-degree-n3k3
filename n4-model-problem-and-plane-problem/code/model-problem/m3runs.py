# M3: f=min p, g=min q, k=min w (hubs (1,1,w)); Gamma={f+g=k}, U={f+g>=k}, R={f+g<k}.
# EXACT certificate that Gamma alternates between the f-wall W={x=0} and the g-wall V={x=1} at least NR-1 times.
import numpy as np,sys,json;from fractions import Fraction as F
NR=int(sys.argv[1]);hx=float(sys.argv[2]);hy=float(sys.argv[3]);dl=float(sys.argv[4]);C=4.
om=np.pi*(NR-1)/2
def fs(x,y):  # value, dx, dy of the curved part of f (x>.1)
    z=np.maximum(x-.1,0);return -z*z*(C+y*y),-2*z*(C+y*y),-2*z*z*y
def gs(x,y):
    v,a,b=fs(1-x,y);return v,-a,b
def rho(x):
    a=np.maximum(-x,0)/.15;b=np.maximum(x-1,0)/.15;return 2*a**2-2*b**2,(-4*a-4*b)/.15
def ka(x,y):
    f,fx,fy=fs(x,y);g,gx,gy=gs(x,y);r,rx=rho(x)
    return f+g+dl*(np.cos(om*(y+1))+r),fx+gx+dl*rx,fy+gy-dl*om*np.sin(om*(y+1))
def planes(fun,X,Y,add=(0,0)):   # tangent planes a x + b y + c ; add=(slope,const) extra affine in x
    x,y=map(np.ravel,np.meshgrid(X,Y));v,a,b=fun(x,y);return np.c_[a+add[0],b,v-a*x-b*y+add[1]]
Y=np.arange(-1.02,1.021,hy)
P=np.r_[[[0,0,0],[1,0,0]],planes(fs,np.arange(.1+hx/2,1.2,hx),Y)]
Q=np.r_[[[0,0,0],[-1,0,1]],planes(gs,1-np.arange(.1+hx/2,1.2,hx),Y)]
X=np.r_[planes(ka,np.arange(0,1.0001,hx),Y),planes(ka,np.arange(-.2,0,hx),Y,(1,0)),planes(ka,1-np.arange(-.2,0,hx),Y,(-1,1))]
mn=lambda T,x,y:(lambda v:(v.min(),int(v.argmin())))(T@np.array([x,y,1.]))
h=lambda x,y:mn(P,x,y)[0]+mn(Q,x,y)[0]-mn(X,x,y)[0]
rows=[-1+2*i/(NR-1) for i in range(NR)]   # cos=+1 (R) for even i, -1 (U) for odd i
print('sizes',len(P),len(Q),len(X))
segs=[('R' if i%2==0 else 'U',(-.15 if i%2==0 else 0.,r),(1. if i%2==0 else 1.15,r)) for i,r in enumerate(rows)]+[('R',(-.15,-1.),(-.15,1.)),('U',(1.15,-1.),(1.15,1.))]
for s,a,b in segs:
    t=np.linspace(0,1,120);v=[h(a[0]+u*(b[0]-a[0]),a[1]+u*(b[1]-a[1])) for u in t];print(s,'float range',min(v),max(v),flush=True) if len(sys.argv)<6 else None
ex=lambda T:[tuple(map(F,map(float,r))) for r in T]
if len(sys.argv)>5:
    PF,QF,XF=ex(P),ex(Q),ex(X);ev=lambda r,z:r[0]*z[0]+r[1]*z[1]+r[2]
    memo={}
    def mins(z):
        if z not in memo:memo[z]=tuple(min(ev(r,z) for r in T) for T in (PF,QF,XF))
        return memo[z]
    def cert(s,a,b,d=0):   # sign on the whole segment by concavity
        ma,mb=mins(a),mins(b);m=(float(a[0]+b[0])/2,float(a[1]+b[1])/2)
        if s=='U':
            w=XF[mn(X,*m)[1]]
            if ma[0]+ma[1]>ev(w,a) and mb[0]+mb[1]>ev(w,b):return 1
        else:
            p=PF[mn(P,*m)[1]];q=QF[mn(Q,*m)[1]]
            if ma[2]>ev(p,a)+ev(q,a) and mb[2]>ev(p,b)+ev(q,b):return 1
        if d>12:raise SystemExit('not certified')
        c=((a[0]+b[0])/2,(a[1]+b[1])/2);return cert(s,a,c,d+1)+cert(s,c,b,d+1)
    q_=lambda z:(F(z[0]).limit_denominator(1000),F(z[1]).limit_denominator(1000))
    rr=[F(-1)+F(2*i,NR-1) for i in range(NR)]
    for i,(s,a,b) in enumerate(segs):
        A,B=q_(a),q_(b)
        if i<NR:A=(A[0],rr[i]);B=(B[0],rr[i])
        print(s,'pieces',cert(s,A,B),flush=True)
    for z in ((F(0),F(-1)),(F(0),F(1))):assert mins(z)[0]==0==ev(PF[1],z)==ev(PF[0],z)
    for z in ((F(1),F(-1)),(F(1),F(1))):assert mins(z)[1]==0==ev(QF[1],z)==ev(QF[0],z)
    print('EXACT: rows alternate R,U; walls x=0 (f) and x=1 (g) active for |y|<=1; runs >=',NR-1)
