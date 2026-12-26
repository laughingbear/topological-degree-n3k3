# T7: P961 (III) as M3 with 3-dimensional chart (X,Y,Z): p_i=i^2-2iX, q_j=j^2-2jY, w_z=z^2+2zX+2zY+2Z, F_z=f+g-w_z, t=1. whole numbers
from fractions import Fraction as F
from collections import Counter
for n in (4,8,16,24):
    I=range(n);Zs=range(-2*(n-1),1);ok=0
    for i in I:
        for j in I:
            X,Y,Z=i,j,i*j
            fp=[x*x-2*x*X for x in I];gq=[y*y-2*y*Y for y in I];f=min(fp);g=min(gq)
            assert fp.count(f)==1==gq.count(g) and fp[i]==f and gq[j]==g
            V={z:f+g-(z*z+2*z*X+2*z*Y+2*Z) for z in Zs}
            ok+=V[-i-j]==0 and all(v<0 for z,v in V.items() if z!=-i-j)
    e=(0,0,-1);N=[(-2*i-2*z,-2*j-2*z,-2) for i in I for j in I for z in Zs]
    dirmin=min(sum(a*b for a,b in zip(e,m)) for m in N)
    # Theorem 4/6 count: hub s=i+j, members ordered along its strip by X; f-walls X=a+1/2 in first half, g-walls Y=b+1/2 in second half
    C=Counter()
    for s in range(2*n-1):
        M=[(i,s-i) for i in I if 0<=s-i<n];k=(len(M)-1)//2
        for r in range(k):
            for u in range(k,2*k): C[(M[r][0],M[u+1][1])]+=1      # wall between member r,r+1 ; between u,u+1
    # Theorem 9: generic e, D_p,D_q,D_x
    ex,ey,ez=1000,1414,-37
    a=[-2*i*ex for i in I];b=[-2*j*ey for j in I];d={z:2*z*(ex+ey)+2*ez for z in Zs};D=[]
    for i in I:
        for j in I:
            s=a[i]+b[j]-d[-i-j];S=abs(s);sg=1 if s>0 else -1
            D.append(max(sum(0<sg*(a[i]-t)<S for t in a),sum(0<sg*(b[j]-t)<S for t in b),sum(0<sg*(t-d[-i-j])<S for t in d.values())))
    D.sort();print('n',n,'members',ok,'of',n*n,'| min e.N',dirmin,'| hubs with "a before b" for one wall pair, most:',max(C.values(),default=0),'(plane: 5) | Theorem 9 median D',D[len(D)//2],'max',D[-1])
