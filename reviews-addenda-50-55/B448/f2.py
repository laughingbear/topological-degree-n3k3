# B448: own encoding of Finite Lemma F2, from the text of P928/P926 only
import itertools as it, sys, random
from pysat.solvers import Solver
V=[(x,y) for x in(0,1) for y in(0,1)]
pts=[('a',w) for w in V]+[('b',w) for w in V]+[('c',w) for w in V]
ix={p:i for i,p in enumerate(pts)}
add=lambda u,v:((u[0]+v[0])%2,(u[1]+v[1])%2)
var={q:i+1 for i,q in enumerate(it.combinations(range(12),4))}
def lit(*q):
    s=1
    for i in range(4):
        for j in range(i+1,4):
            if q[i]>q[j]: s=-s
    return s*var[tuple(sorted(q))]
members=[(ix['a',add(u,v)],ix['b',u],ix['c',v]) for u in V for v in V]
def windows():
    W=[]
    for step in (0,1):
        for x in(0,1):
            for y in(0,1):
                z=(x+y)%2
                f=(lambda e,o:(e,o)) if step==0 else (lambda e,o:(o,e))
                W.append([ix['a',f(0,z)],ix['a',f(1,z)],ix['b',f(0,x)],ix['b',f(1,x)],ix['c',f(0,y)],ix['c',f(1,y)]])
    return W
W=windows()
def gp():
    C=[]
    for e in it.combinations(range(12),2):
        R=[i for i in range(12) if i not in e]
        for r,s,t,u in it.combinations(R,4):
            p,q=e
            P=[(lit(p,q,r,s),lit(p,q,t,u),1),(lit(p,q,r,t),lit(p,q,s,u),-1),(lit(p,q,r,u),lit(p,q,s,t),1)]
            for tot in(1,-1):
                for ch in it.product((1,-1),repeat=3):
                    cl=[]
                    for (A,B,g),c in zip(P,ch):   # A has sign c, B sign c*tot*g : product*g = tot
                        cl+=[-c*A,-c*tot*g*B]
                    C.append(cl)
    return C
def rel5(five):  # coefficients of linear relation of 5 vectors
    return [(-1)**i*lit(*[five[j] for j in range(5) if j!=i]) for i in range(5)]
def nocross(ms):
    C=[]
    for T,U in it.combinations(ms,2):
        S=set(T)&set(U); assert len(S)<2
        if S:
            a=S.pop(); p,pp=[x for x in T if x!=a]; q,qq=[x for x in U if x!=a]
            co=[lit(a,pp,q,qq),-lit(a,p,q,qq),lit(a,p,pp,qq),-lit(a,p,pp,q)]
            L=[co[0],co[1],-co[2],-co[3]]
            C+=[[-l for l in L],L]
        else:
            for d in list(T)+list(U):
                f=[x for x in list(T)+list(U) if x!=d]
                L=[c if x in T else -c for x,c in zip(f,rel5(f))]
                C+=[[-l for l in L],L]
    return C
def equal(ws):
    C=[]
    for w in ws[1:]:
        for q in it.combinations(range(6),4):
            A=lit(*[ws[0][i] for i in q]);B=lit(*[w[i] for i in q]); C+=[[A,-B],[-A,B]]
    return C
def solve(C,name='cadical153'):
    with Solver(name=name,bootstrap_with=C) as s: return s.solve(), (s.get_model())
if __name__=='__main__':
    G=gp();F=nocross(members);E=equal(W)
    print('clauses',len(G),len(F),len(E),len(G+F+E))
    # union-find classes
    par={}
    def find(x):
        while par.get(x,x)!=x:x=par[x]
        return x
    for i in range(0,len(E),2):
        a,b=E[i][0],-E[i][1]
        for s in(1,-1): 
            r,t=find(s*a),find(s*b)
            if r!=t: par[r]=t
    cls={find(v) for v in range(1,496)}|{find(-v) for v in range(1,496)}
    print('classes',len(cls)//2,'self-negative',any(find(v)==find(-v) for v in range(1,496)))
    print('ALL            ',solve(G+F+E)[0])
    print('ALL glucose4   ',solve(G+F+E,'glucose4')[0])
    print('no equal       ',solve(G+F)[0])
    print('step 10 only   ',solve(G+F+equal(W[:4]))[0],' step 01 only',solve(G+F+equal(W[4:]))[0])
    print('each step equal in itself only',solve(G+F+equal(W[:4])+equal(W[4:]))[0])
    print('crossings allowed',solve(G+E)[0])
    print('no relations   ',solve(F+E)[0])
    print('7 of 8         ',[solve(G+F+equal(W[:i]+W[i+1:]))[0] for i in range(8)])
    print('6 of 8         ',[solve(G+F+equal([w for k,w in enumerate(W) if k not in z]))[0] for z in it.combinations(range(8),2)])
    m=lambda a,b,c:(ix['a',a],ix['b',b],ix['c',c])
    three=[m((0,1),(0,1),(0,0)),m((1,1),(0,1),(1,0)),m((1,1),(1,1),(0,0))]
    assert all(t in members for t in three)
    print('three members  ',solve(G+nocross(three)+E)[0])
    C=G+F+E
    with open('f2.cnf','w') as f:
        f.write(f'p cnf 495 {len(C)}\n'); f.writelines(' '.join(map(str,c))+' 0\n' for c in C)
    with Solver(name='glucose4',bootstrap_with=C,with_proof=True) as s:
        print('proof run',s.solve()); pr=s.get_proof()
    open('f2.drup','w').write('\n'.join(pr)+'\n'); print('proof lines',len(pr))
