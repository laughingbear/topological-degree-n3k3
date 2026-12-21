import sys,random; sys.path.insert(0,'/home/claude/review88/rev')
from core import *; from q88 import *
rng=random.Random(5); rv=lambda: tuple(rng.randint(-10**6,10**6) for _ in range(4)); wrong=0; tot=0
for _ in range(60):
    V=rng.choice([8,10,12]); G=[rv() for _ in range(V)]; S=flip_odd(G); AS=A_(S)
    T=[rv() for _ in range(5)]; c=rv()
    lhs=I_safe(edges(T),cone_chain(G,c))-I_safe(edges(T),cone_chain(S,c))
    rhs_wrong=sum(I_safe(edges(T),lune_chain(G,j)) for j in range(2,V+1,2))   # even j paired with Gamma* : wrong
    lhsA=I_safe(edges(T),cone_chain(G,c))-I_safe(edges(T),cone_chain(AS,c))
    tot+=1; wrong+= (lhs!=rhs_wrong)
    # also lambda with wrong half assignment
print('negative control: wrong-parity identity fails on',wrong,'of',tot)
cnt=0;tt=0
for _ in range(40):
    V=rng.choice([8,10,12]); G=[rv() for _ in range(V)]; S=flip_odd(G); H,Q=halves(G)
    lam_wrong=sum(I_safe(edges(A_(Q if j%2 else H)),lune_chain(G,j)) for j in range(1,V+1))
    tt+=1; cnt+= (x2(G)!=x2(S)+lam_wrong)
print('negative control: swapped K_j fails on',cnt,'of',tt)
