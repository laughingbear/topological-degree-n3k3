# exact checks for T6, T7 and the renumbering; whole numbers / fractions only
from fractions import Fraction as F
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)))
def crosses(e_q,e_p,w,t):  # line a=w-t*b meets the box hull(e_q) x hull(e_p) ?
    lo=min(e_p)+t*min(e_q)-w; hi=max(e_p)+t*max(e_q)-w
    return lo<=0<=hi
for m in (4,8,16,32):
    M=m; Q=4*(M+m)                      # T6
    P=[F(1,Q**(2*k)) for k in range(1,m+1)]; q=[F(1,Q**(2*j-1)) for j in range(1,m+1)]
    tot=near=0
    for j in range(1,m+1):
        for k in range(1,j):
            tot+=1; near+=crosses(q,P,0,Q**(2*(j-k)))   # weakest box: everything
    # T7: e=-(third gradient coordinate): p,q give 0, w gives -2
    I=range(1,m+1); near7=sum(crosses([0]*m,[0]*m,-2,1) for i in I for j in I)
    print("T6 m",m,"triples",tot,"line meets even the FULL box:",near,"| T7 triples",m*m,"near:",near7)
# T7 membership (values are squares, zero only at the triple)
m=6;I=range(1,m+1)
ok=all(sum(1 for k in I if (k-i)**2==0)==1 and sum(1 for k in I if (k-j)**2==0)==1 and sum(1 for z in range(-2*m,-1) if (z+i+j)**2==0)==1 for i in I for j in I)
i,j,k,l,z=2,5,3,1,-4
c=(i*i,j*j,1,i,j,i*j)
dot=lambda u,v:sum(x*y for x,y in zip(u,v))
print("T7 values",dot(c,(1,0,k*k,-2*k,0,0))==(k-i)**2,dot(c,(0,1,l*l,0,-2*l,0))==(l-j)**2,dot(c,(1,1,z*z,2*z,2*z,2))==(z+i+j)**2,ok)
# renumbering: S1 grid (x_i,b_j,a_{i+j}), 0<=i,j<3M ; window k in [2M,3M), j' in [M,2M)
for M in (1,2,5,9):
    S={(r,s,r+s) for r in range(3*M) for s in range(3*M)}
    print("renumber",M,all((k+jj-3*M,3*M-jj,k) in S for k in range(2*M,3*M) for jj in range(M+1,2*M+1)),
      "naive full window:",all((k+jj-3*M,3*M-jj,k) in S for k in range(3*M) for jj in range(3*M)))
# two charts: b,b' with equal gradient are BOTH active (v3=1 and v3=-1). Vectors a=(1,0,0,0,0), b=(0,1,0,0,0), b'=(0,1,0,0,1)
# lowest q at v=(v1,v2,s): q=0, q'=s : b active for s=1, b' for s=-1
print("chart +: q,q'=",0,1," chart -: q,q'=",0,-1)
