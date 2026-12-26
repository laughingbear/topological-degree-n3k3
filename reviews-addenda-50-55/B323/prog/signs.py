import itertools
def ok(seq):  # seq of signs (0 allowed) in base order: positive-base exp sum f(0)=0, f>0 off 0: necessary sign test
    nz=[s for s in seq if s!=0]
    return len(nz)>=3 and nz[0]>0 and nz[-1]>0 and any(s<0 for s in nz)
# S1: 5 single eigenvalues, every coordinate is a row
S1=[c for c in itertools.product([-1,0,1],repeat=5) if all(ok(c[:j]+c[j+1:]) for j in range(5))]
print("S1 surviving patterns:",S1)
# S2: double at position p (free sign per row seen from 1-dim rows, sign set D in {-1,1} chosen per row), singles signs
bad=[]
for p in range(4):
    for s in itertools.product([-1,0,1],repeat=3):
        singles=[i for i in range(4) if i!=p]
        sg=dict(zip(singles,s))
        good=True
        for j in singles:  # row in 1-dim space j; double coefficient free nonzero sign (or zero)
            if not any(ok(tuple(d if i==p else sg[i] for i in range(4) if i!=j)) for d in (-1,0,1)):
                good=False;break
        if good: bad.append((p,s))
print("S2 surviving (pos,singles signs):",bad)
# sanity: 4 rows, diag 5 distinct, one non-row coordinate p
for p in range(5):
    S=[c for c in itertools.product([-1,0,1],repeat=5) if all(ok(c[:j]+c[j+1:]) for j in range(5) if j!=p)]
    print("4 rows, non-row pos",p,":",len(S),S[:3])
