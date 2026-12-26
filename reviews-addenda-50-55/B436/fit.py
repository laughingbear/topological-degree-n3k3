from real import *
import math,cmath
def params(P):
    k=len(P)//2;a,b=P[0],P[k];th=2*math.pi/k
    z=[complex(b[i]/b[0],b[i+1]/b[0])/complex(a[i]/a[0],a[i+1]/a[0]) for i in(1,3)]
    best=None
    for j in range(k):   # q-index choice
        A=[cmath.phase(z[q-1]*cmath.exp(-1j*q*j*th)) for q in(1,2)]
        if best is None or abs(A[0])+abs(A[1])<best[0]: best=(abs(A[0])+abs(A[1]),A)
    A=best[1]; L=[math.log(abs(x)) for x in z]
    # A1=s t-b t^3; A2=2 s t-8b t^3 ; L1=-a t2+c t4; L2=-4a t2+16c t4
    b=(2*A[0]-A[1])/(6*th**3); s=(A[0]+b*th**3)/th
    c=(L[1]-4*L[0])/(12*th**4); a=(c*th**4-L[0])/th**2
    return s,a,b,c
if __name__=='__main__':
    for hd,P in load('FAMILY-two-orbits.txt'):
        k=len(P)//2; par=params(P); t=test(k,par); print(2*k,par,t[0:2] if t else t,t and t[3])
        if t and t[1]==7.5:
            for K in (k+1,k+2,30,40): 
                u=test(K,par); print('    k',K,u and (u[0],u[1],u[3]))
