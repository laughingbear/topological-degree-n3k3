import itertools
from model import *
o=list(range(7)); S=Struct(hept_splits(o)); E=o
bad2=0
for i,j in itertools.combinations(E,2):
    d=min((j-i)%7,(i-j)%7)
    L=S.deg3_links(i,j,E)
    exp=[frozenset({(i-1)%7,(i+1)%7,(i+3)%7})] if (j-i)%7==2 else ([frozenset({(j-1)%7,(j+1)%7,(j+3)%7})] if (i-j)%7==2 else [])
    if set(L)!=set(exp): bad2+=1
print("Lemma 2 failures on heptagon:",bad2)
# Lemma 5: s,s' and K = other 5
bad5=0
for s,sp in itertools.permutations(E,2):
    K=[e for e in E if e not in (s,sp)]
    d=min((sp-s)%7,(s-sp)%7)
    I=len(S.P(s,K)&S.P(sp,K))
    if {1:2,3:1,2:0}[d]!=I: bad5+=1
print("Lemma 5 failures:",bad5)
# Lemma 4: kk'|L, outside p,q: partner pairs one L corner one outside, disjoint
bad4=0
for k,kp in itertools.permutations(E,2):
    E7=E
    for L in S.deg3_links(k,kp,E7):
        K=[e for e in E if e not in (k,kp)]
        Pk,Pkp=S.P(k,K),S.P(kp,K)
        if not (len(Pk&L)==1 and len(Pkp&L)==1 and not (Pk&Pkp)): bad4+=1
print("Lemma 4 failures:",bad4)
# Lemma 1 in the model is the definition; but check: splits determine the cyclic order up to reflection
cnt={}
for oo in all_cyclic_orders(E):
    key=frozenset(hept_splits(oo).items()); cnt[key]=cnt.get(key,0)+1
print("distinct split systems from 360 orders:",len(cnt), "max multiplicity",max(cnt.values()))
