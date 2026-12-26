# T7 family one dimension up: gradients P=(-2i,0,0) Q=(0,-2j,0) hubs (-2(i+j))->z: hub gradient sign: member zero on a,b,x with p+q-w=0
# rank gap in direction v1: point p+q -> -2i, hub 2z=-2(i+j); hubs z=-(n-1)..0 with weights; share of triples with > M hubs between
from fractions import Fraction as Fr
for n in (8,16,32,64):
    # exact member check: values (k-i)^2,(k-j)^2,(z+i+j)^2 from coefficients (i^2,j^2,1,i,j,ij)
    ok=True
    if n<=16:
        for i in range(n):
            for j in range(n):
                c=(i*i,j*j,1,i,j,i*j)
                va=[sum(x*y for x,y in zip(c,(1,0,k*k,-2*k,0,0))) for k in range(n)]
                vb=[sum(x*y for x,y in zip(c,(0,1,k*k,0,-2*k,0))) for k in range(n)]
                vx={z:sum(x*y for x,y in zip(c,(1,1,z*z,2*z,2*z,2))) for z in range(-2*n+2,1)}
                ok&=[k for k in range(n) if va[k]==0]==[i] and [k for k in range(n) if vb[k]==0]==[j] and [z for z in vx if vx[z]==0]==[-i-j] and min(va+vb+list(vx.values()))==0
    print(n,ok,'share with >4 hubs strictly between, direction v1:',float(Fr(sum(max(j-1,0)>4 for i in range(n) for j in range(n)),n*n)))
