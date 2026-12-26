# structured exact examples
from t import *
from math import tan,pi
def u(th):
    s=F(round(tan(th/2)*10**6),10**6); return (1-s*s)/(1+s*s),2*s/(1+s*s)
print("A. rotated polygons, two a's with different a2, b and x constant directions")
for m in (4,6,8,12):
    B=[];X=[]
    for j in range(m):
        c,s=u(-3+2*pi*j/m*0.999); B.append([F(0),F(1),F(1),-c,-s])
        c,s=u(-3+2*pi*(j+.5)/m*0.999); X.append([F(-1),F(-1),F(1),-c,-s])
    A=[[F(1),F(0)]+[F(0)]*3,[F(1),F(1,10)]+[F(0)]*3]
    R=allm(A,B,X); o=cyc(R,A,B,X); S=[R[z][0] for z in o]
    print(m,'members',len(R),'maxlin',maxlin(R),'alternations a,b,x',[alt([s[g] for s in S]) for g in range(3)],flush=True)
print('B. same example, one dimension up (T7) with negative hubs: all n^2 triples')
for n in (3,5,8,12):
    r_=range(-n,n+1); ok=0
    for i in r_:
        for j in r_:
            L=(i*i,j*j,1,i,j,i*i+j*j+(i+j)**2)
            va=[dot(L,(1,0,z*z,-2*z,0,0)) for z in r_]; vb=[dot(L,(0,1,z*z,0,-2*z,0)) for z in r_]
            vx=[dot(L,(-1,-1,z*z,2*z,2*z,1)) for z in range(-2*n,2*n+1)]
            ok+= all((v>0)!=(z==i) and v>=0 for z,v in zip(r_,va)) and all((v>0)!=(z==j) and v>=0 for z,v in zip(r_,vb)) and all((v>0)!=(z==-i-j) and v>=0 for z,v in zip(range(-2*n,2*n+1),vx))
    print(2*n+1,'per group a,b; members',ok,'of',(2*n+1)**2)
