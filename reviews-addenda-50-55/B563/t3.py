# real examples, exact fractions: (1) member test done directly, (2) the same vectors must satisfy all my sign clauses, (3) wrong slots must fail, (4) hub splitting
from chk import *
D='../files/ex/K1/eq/';R=lambda x:F(float(x)).limit_denominator(10**7);rnd=random.Random(7)
def load(fn,na,nb,k=10**9):
    L=open(D+fn).read().split('\n');n,_,N=map(int,L[0].split());t=[R(z) for z in L[1].split()];e=lambda:F(rnd.randint(-1000,1000),k)
    A=[t[4*i:4*i+4] for i in range(n)][:na];X=[t[4*(n+i):4*(n+i)+4] for i in range(n)];B=[[t[13*n+i]]+t[8*n+3*i:8*n+3*i+3] for i in range(n)][:nb]
    mem=[tuple(map(int,l.split()[:3])) for l in L[2:2+N]];h=[R(l.split()[3]) for l in L[2:2+N]];nx=max(m[2] for m in mem)+1
    if not k:e=lambda:0
    j=lambda b:e() if b else 0
    A=[(F(1),a[0]+j(a[0]),a[1]+e(),a[2]+e(),a[3]+e()) for a in A];B=[(b[0]+j(b[0]),F(1),b[1]+e(),b[2]+e(),b[3]+e()) for b in B]
    assert all(x[0]==1 for x in X[:nx])
    return A,B,[(F(1),F(1),x[1]+e(),x[2]+e(),x[3]+e()) for x in X[:nx]],mem,h
def coef(a,b):d=1-a[1]*b[0];return (1-b[0])/d,(1-a[1])/d          # A(1,a2)+B(b1,1)=(1,1)
def zed(a,b,x,h):                                                   # functional with z3=h, z5=1 that is 0 on a,b,x
    c,d=coef(a,b);L=[c*a[i]+d*b[i]-x[i] for i in(2,3,4)];assert L[1]>0;u=-(L[0]*h+L[2])/L[1]
    P=a[2]*h+a[3]*u+a[4];Q=b[2]*h+b[3]*u+b[4];y2=(b[0]*P-Q)/(1-a[1]*b[0]);return(-P-a[1]*y2,y2,h,u,F(1))
dot=lambda z,v:sum(i*j for i,j in zip(z,v))
def ismem(A,B,X,m,h):
    a,b,x=m;z=zed(A[a],B[b],X[x],h);return all((dot(z,v)==0) if i==j else dot(z,v)>0 for V,j in((A,a),(B,b),(X,x)) for i,v in enumerate(V))
def dirok(A,B,X):return all(a[1]<1 and b[0]<1 and a[1]*b[0]<1 and coef(a,b)[0]*a[3]+coef(a,b)[1]*b[3]-x[3]>0 for a in A for b in B for x in X)
def test(fn,bent,cuts,slots,hm):
    A,B,X,mem,h=load(fn,3,3);assert dirok(A,B,X) and all(ismem(A,B,X,m,q) for m,q in zip(mem,h))
    m=Model(len(X),len(cuts),bent);G=m.gp(hm);val,err=chirotope(m,A+B+X+helpers(cuts));assert not err,err[:2]
    bad=sum(not any(val[abs(l)]==(1 if l>0 else -1) for l in c) for c in G if all(abs(l) in val for l in c))
    ass=[k*z for k,z in val.items()]
    for sl,txt in((slots,'true slots'),(slots[1:]+slots[:1],'slots shifted by one member (must fail)')):
        M=[c for (a,b,x),s in zip(mem,sl) for c in m.member(a,3+b,3+3+x,s)]
        print(fn,txt,'| members exact: yes | violated relations',bad,'|',solve(G+M,assume=ass)[0],flush=True)
for fn,bent,k in(('slot_3_2_v0',0,2),('slot_3_2_v2',1,2),('slot_3_3_v1noslots',1,3)):
    _,_,_,mem,h=load(fn,3,3);o=sorted(h);cuts=[(o[3*i-1]+o[3*i])/2 for i in range(1,k)];sl=[sum(q>c for c in cuts) for q in h]
    print(fn,'(a,b,slot):',[(*q[:2],s) for q,s in zip(mem,sl)])
    if k==2:assert all(len({q[0] for q,s in zip(mem,sl) if s==j})==3==len({q[1] for q,s in zip(mem,sl) if s==j}) for j in(0,1))
    test(fn,bent,cuts,sl,9 if k==2 else 2)
# hub splitting on real families in which one hub serves several members
for fn in('str_6','bent_9','both_9','one_8'):
    n=int(open(D+fn).readline().split()[0]);A,B,X,mem,h=load(fn,n,n,0)
    good=[(m,q) for m,q in zip(mem,h) if dirok(A,B,X)and ismem(A,B,X,m,q)]
    eps=F(1,10**12);Y=[]
    for (a,b,x),_ in good:
        c,d=coef(A[a],B[b]);Y.append(tuple((X[x][i]+eps*(c*A[a][i]+d*B[b][i]))/(1+eps) for i in range(5)))
    ok=dirok(A,B,Y) and all(y[0]==y[1]==1 for y in Y) and all(ismem(A,B,Y,(m[0],m[1],i),q) for i,(m,q) in enumerate(good))
    print(fn,'members',len(good),'of',len(mem),'on',len({m[2] for m,_ in good}),'hubs -> after splitting: own hub for each, all still members, (DIR) kept:',ok,flush=True)
