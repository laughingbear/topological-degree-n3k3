# all orders of a 3x3 table: Lemma N + step 4 on all nine 2x2 parts
from itertools import permutations
subs=[(i,k,j,l) for i in range(3) for k in range(i+1,3) for j in range(3) for l in range(j+1,3)]
btw=lambda x,a,b:min(a,b)<x<max(a,b)
def N(t,s): i,k,j,l=s; return btw(t[3*i+j],t[3*k+j],t[3*i+l])
def V(t,s): i,k,j,l=s; return not btw(t[3*k+l],t[3*k+j],t[3*i+l])
ok=n=v=0
for t in permutations(range(9)):
    a=all(N(t,s) for s in subs); n+=a
    b=all(V(t,s) for s in subs); v+=b
    ok+=a and b
print('orders with N everywhere',n,' with V\'\' everywhere',v,' with both',ok)
# control: without t33 (its place in the order irrelevant): use only parts not containing cell (2,2)
subs2=[s for s in subs if not (s[1]==2 and s[3]==2)]
print('both, parts without t33:',sum(all(N(t,s) and V(t,s) for s in subs2) for t in permutations(range(9))))
# which 2x3 tables survive
subs3=[s for s in subs if s[1]<2]
print('2x3 table survivors:',sum(all(btw(t[3*i+j],t[3*k+j],t[3*i+l]) and not btw(t[3*k+l],t[3*k+j],t[3*i+l]) for i,k,j,l in subs3) for t in permutations(range(6))))
# the short proof: N conditions of all cells i,j<=2 (they never involve the value O=t33), V'' only on the five parts it names
five=[(0,1,0,2),(0,1,1,2),(0,2,0,1),(1,2,0,1),(0,1,0,1)]
print("N on all nine parts + V'' on the five parts without t33:",sum(all(N(t,s) for s in subs) and all(V(t,s) for s in five) for t in permutations(range(9))))
