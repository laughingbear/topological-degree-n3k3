import itertools,random
from fractions import Fraction as Fr
# (1) Lemma 21 type count floor(x)+1<=ceil(2x) for x>=1
import math
assert all(math.floor(Fr(a,b))+1<=math.ceil(2*Fr(a,b)) for b in range(1,60) for a in range(b,8*b))
# (2) word check of Remark 5.4: letters with above/below flag, words with r runs (1 letter per run; also 2 letters in one run across the crossing)
def bad(word):
    # word list of (letter, above). forbid subsequence a b a b a with both b above ; b a b a b with both a below
    def has(x,y,fl):
        st=0
        for l,ab in word:
            want=(x,y,x,y,x)[st]
            if l==want and (l!=y or ab==fl):
                st+=1
                if st==5: return True
        return False
    return has('a','b',True) or has('b','a',False)
mx=0
for L in range(1,15):
    for w in itertools.product('ab',repeat=L):
        runs=1+sum(w[i]!=w[i+1] for i in range(L-1))
        if runs<=mx: continue
        for cut in range(L+1):
            if not bad([(w[i],i>=cut) for i in range(L)]): mx=max(mx,runs)
print('max runs allowed by the two rules',mx)
# (3) symmetric placing of the infinite grid with groups on lines
S=[2,2,11,22,7];T=[3,5,1,2,3]
P=lambda D,k,v:[Fr(d)**k*x for d,x in zip(D,v)]
a=lambda i:P(T,i,[1,1,0,0,0]); b=lambda j:P(S,j,[0,0,1,1,0]); c=lambda k:P(S,k,[1,0,0,0,1])
U=[Fr(s,t) for s,t in zip(S,T)]
def prop(x,y):
    r=[p/q for p,q in zip(x,y) if q!=0]; return all((p==0)==(q==0) for p,q in zip(x,y)) and len(set(r))==1 and r[0]>0
ap=lambda D,v:[d*x for d,x in zip(D,v)]
for i in range(-4,5):
    assert prop(ap(T,a(i)),a(i+1)) and prop(ap(T,b(i)),b(i+1)) and prop(ap(T,c(i)),c(i))
    assert prop(ap(U,a(i)),a(i-1)) and prop(ap(U,b(i)),b(i)) and prop(ap(U,c(i)),c(i+1))
import sympy
assert all(sympy.Matrix([a(j-k),b(j),c(k)]).rank()==3 for j in range(-3,4) for k in range(-3,4))
print('symmetric placing in R^5 exists: rays distinct, members independent')
# (4) 54.23 constants
e=Fr(1,130)
print('72c1/(eps c)<=1/4:',72*e/300/e, ' low pairs coefficient', e/2*Fr(300**2,1024)/e**2, '>9')
print('5(n-1)/n>=4 at n=5', Fr(5*4,5))
# (5) lambda table
for n,l in zip([4,5,6,7,8,9,10,12,14,16],[16,20,25,29,36,39,44,61,71,86]): print(n,round(l/n**1.5,3),end='; ')
print()
# (6) A_1 / 2D for simplices and 2h-[lam_v>0]=(a-3)+[even]
for sv in (1,-1):
    for A in range(5):
        j=A+(sv>0); h=1 if j>=4 else -1 if j<=1 else 0
        assert 2*h-(sv>0)==(A-3)+(j%2==0)
