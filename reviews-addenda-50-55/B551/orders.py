# EXACT. All orders of the nine times t_ij (index 1 = outermost corner). own program, no code shared.
from itertools import permutations, combinations
R=[(i,k,j,l) for i,k in combinations(range(3),2) for j,l in combinations(range(3),2)]
btw=lambda x,a,b:(a<x<b) or (b<x<a)
n=nN=n4=both=0; selfhub=0; ex=[]
minus=[]
for t in permutations(range(9)):
    T=lambda i,j:t[3*i+j]
    N=all(btw(T(i,j),T(k,j),T(i,l)) for i,k,j,l in R)
    S=all(not btw(T(k,l),T(k,j),T(i,l)) for i,k,j,l in R)
    n+=1; nN+=N; n4+=S; both+=N and S
    # only the hubs that the table itself supplies
    ok=True
    H=lambda c:[T(c[1],j) for j in range(3)] if c[0]=='p' else [T(i,c[1]) for i in range(3)]
    for i,k,j,l in R:
        e,A,B,O=T(i,j),T(k,j),T(i,l),T(k,l); hp,hq=H(('p',k)),H(('q',l))
        inc=lambda hs,s:any(h<s for h in hs) and any(h>s for h in hs)
        # Lemma N by contradiction needs P,Q,F1,F2 increasing + g,h in the right range
        if inc(hp,e) and inc(hp,B) and inc(hq,e) and inc(hq,A):
            if e<A and e<B and any(e<g<B and g<A for g in hp) and any(e<h<A and h<B for h in hq): ok=False
            if e>A and e>B and any(e>g>B and g>A for g in hp) and any(e>h>A and h>B for h in hq): ok=False
        if A<O<e<B and any(e<a<B for a in hp): ok=False
        if B<O<e<A and any(e<h<A for h in hq): ok=False
        if A<e<O<B and any(A<h<e for h in hq): ok=False
        if B<e<O<A and any(B<a<e for a in hp): ok=False
        if not ok: break
    selfhub+=ok
print("orders",n,"| Lemma N everywhere:",nN,"| step 4 everywhere:",n4,"| both:",both)
print("orders NOT excluded if only the table's own hubs may be used:",selfhub)
# sub-shapes: is 2x3 or 3x3 minus something enough?
for rows,cols in((2,3),(3,2),(2,4),(2,5),(3,3)):
    if rows*cols>9:
        pass
    R2=[(i,k,j,l) for i,k in combinations(range(rows),2) for j,l in combinations(range(cols),2)]
    c=0
    if rows*cols<=9:
        for t in permutations(range(rows*cols)):
            T=lambda i,j:t[cols*i+j]
            c+=all(btw(T(i,j),T(k,j),T(i,l)) and not btw(T(k,l),T(k,j),T(i,l)) for i,k,j,l in R2)
        print(rows,"x",cols,"orders left:",c)
# with ONE of the nine 2x2 subtables dropped
for drop in R:
    c=0
    for t in permutations(range(9)):
        T=lambda i,j:t[3*i+j]
        for r in R:
            if r==drop: continue
            i,k,j,l=r
            if not btw(T(i,j),T(k,j),T(i,l)) or btw(T(k,l),T(k,j),T(i,l)): break
        else: c+=1
    print("drop subtable rows",drop[0]+1,drop[1]+1,"cols",drop[2]+1,drop[3]+1,"-> orders left",c)
