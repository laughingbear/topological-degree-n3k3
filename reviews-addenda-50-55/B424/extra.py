import my
from my import *
# negative controls + rule 2 (Remark 3)
T,G,_=build(5,set()); X,p=chart(5,1,Fr(1,2**40)); Y,Z,S,*_r=fill(G,X,p)
check(T,Y,Z,S)
for name,TT,ZZ in (('drop',T,Z[:-1]),('dup-move',T,Z[1:]+[Z[5][:3]+(Z[90][3],)])):
    try: check(TT,Y,ZZ,S); print(name,'NOT CAUGHT')
    except AssertionError: print(name,'caught')
src=open('my.py').read().replace("""            if e%3==2:
                i= e+1 if (j==1 or (j,k) in up) else e-2
            else: i=3*(e//3)""","            i=2*(e//2)")
ns={}; exec(src,ns); 
for m in (5,6,7,8):
    T,G,N=ns['build'](m,set()); eps=Fr(1)
    while 1:
        X,p=ns['chart'](m,1,eps)
        if ns['signs_ok'](T,G,X,p): break
        eps/=16
    Y,Z,S,new,g,L,st=ns['fill'](G,X,p); r=ns['check'](T,Y,Z,S)
    F={f for t in T for f in itertools.combinations(t,3)}
    mem=[(('A',j-k),('B',j),('C',k)) for j in range(1,m+1) for k in range(1,m+1) if (j-k)%2==0]
    mem=[f for f in mem if f in F]; E=[e for f in mem for e in itertools.combinations(f,2)]
    print('rule2 m',m,'points',len(r[1]),'members',len(mem),'expected',m*m//2,'edge-disjoint',len(E)==len(set(E)))
