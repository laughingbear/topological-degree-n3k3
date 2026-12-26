# Example D (5-space, vectors in R^6), group a flat: W = span(e1,e2,e4). T7 by numbers.
from fractions import Fraction as Fr
from itertools import combinations,permutations
import sympy
n=8
a={x:(x*x,-2*x,0,1,0,0) for x in range(n)}; b={y:(y*y,0,-2*y,0,1,0) for y in range(n)}; c={z:(z*z,2*z,2*z,1,1,2) for z in range(-2*(n-1),1)}
f={(i,j):(1,i,j,i*i,j*j,i*j) for i in range(n) for j in range(n)}
dot=lambda u,v:sum(p*q for p,q in zip(u,v))
for (i,j),y in f.items():
    for fam,z in ((a,i),(b,j),(c,-i-j)):
        for k,v in fam.items(): assert dot(y,v)==0 if k==z else dot(y,v)>0
print('members',len(f),'corners',4*n-1,'ranks of groups',[sympy.Matrix(list(g.values())).rank() for g in(a,b,c)])
# step 0: x0,x1 = a_0,a_1 (edge of the polygon), v=a0+s a1
s=Fr(1,3); v=[p+s*q for p,q in zip(a[0],a[1])]
mem={k:[Fr(t)/dot(y,v) for t in y] for k,y in f.items() if k[0]>1}
print('y(v)>0 for all kept members:',all(dot(f[k],v)>0 for k in mem),' kept',len(mem))
# directions = coordinates (3,5,6): R^6/W is 3-dimensional
u=lambda w:(w[2],w[4],w[5])
print('rank of the directions of b0,b1,c0:',sympy.Matrix([u(b[0]),u(b[1]),u(c[0])]).rank(),'(1 line in step 1 says 2)')
def cone(r,p,q):
    M=sympy.Matrix([u(p),u(q)]).T
    if sympy.Matrix([u(p),u(q),u(r)]).rank()==3: return False
    x=(M.T*M).inv()*M.T*sympy.Matrix(u(r)); return x[0]>0 and x[1]>0
cnt=sum(cone(r,b[j],c[z]) for j in b for z in c for r in [b[k] for k in b if k!=j]+[c[k] for k in c if k!=z])
print('corners between a b and a c direction:',cnt)
# hub coordinate (order of the hubs) in W/v
w=lambda x:(a[x][0],a[x][1],a[x][3]); W0,W1=w(0),w(1)
l=sympy.Matrix(W0).cross(sympy.Matrix(W1)); 
sg=1 if l.dot(sympy.Matrix(w(2)))>0 else -1
vv=sympy.Matrix([v[0],v[1],v[3]]); m=vv.cross(l)*1
tau={x:sympy.nsimplify((m.dot(sympy.Matrix(w(x))))/(sg*l.dot(sympy.Matrix(w(x))))) for x in range(2,n)}
print('hub order',sorted(tau,key=lambda x:tau[x]))
# hub index of the pair (b_j,c_z) is i=-z-j. Lemma N false: e on one side of A and B, hubs of p',q' everywhere
p,P,q,Q=2,3,-5-2,-6-2+0
t=lambda j,z:-z-j
print('p=b2,p\'=b1,q=c-7,q\'=c-8: e,A,B,O=',t(2,-7),t(1,-7),t(2,-8),t(1,-8),' hubs of p\':0..7, hubs of q\':',[i for i in range(n) if 0<=8-i<n])
print('p=b3,p\'=b1,q=c-6,q\'=c-8: e,A,B =',t(3,-6),t(1,-6),t(3,-8),'hub 4 of p\' and q\' in the gap (3,5):',(4,1) in f,(4,8-4) in f)
# 3x3 tables of members in D exist at all orders? count tables, with 9 different times
t=lambda j,z:-z-j
print('N: p=b3,p\'=b1,q=c-6,q\'=c-9: e,A,B =',t(3,-6),t(1,-6),t(3,-9),'; hub 4 of p\' and of q\' lies in the gap after e; hubs 2 and 7 of both are around:',all((h,1) in f and (h,9-h) in f for h in(2,4,7)))
print('V: p=b0,p\'=b3,q=c-5,q\'=c-7: A,O,e,B =',t(3,-5),t(3,-7),t(0,-5),t(0,-7),'a=6:',(6,3) in f)
F=lambda k:f[k]
def d(s,t_): return [Fr(x)/dot(f[t_],v)-Fr(y)/dot(f[s],v) for x,y in zip(f[t_],f[s])]
s,e,aa=(4,3),(5,0),(6,3)
D=[-x for x in d(s,e)],[-x for x in d(e,aa)],[-x for x in d(s,aa)]
print('   d(O,e)+d(e,a)=d(O,a):',[x+y for x,y in zip(D[0],D[1])]==D[2],'signs of d(O,e) on b3,c-7,b0,c-5:',[(dot(D[0],w)>0)-(dot(D[0],w)<0) for w in(b[3],c[-7],b[0],c[-5])],'signs of d(e,a) on b0,c-5,b3,c-9:',[(dot(D[1],w)>0)-(dot(D[1],w)<0) for w in(b[0],c[-5],b[3],c[-9])])
