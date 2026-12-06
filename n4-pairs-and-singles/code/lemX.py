# Lemma X' test: fan of z (side +1) in C1 and in C1^(X), X = other points of U (singles and adjacent pairs, far apart); max over ALL sign patterns
# of w_z(C1) + w_z(C1^X), compared with V - 3 - |X| (Lemma X, sparse X) and V - 3 - |X| + k (k = number of pairs in X).
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from xmix import Enc
def maxsum(V,z,X):
    E=Enc(V); lits=[]; nm=0
    for N in ((),tuple(sorted(X))):
        for d in range(2,V-2):
            p,m=E.slot(z,(z+d)%V,N); lits+=[p,-m]; nm+=1
    lo,hi=-nm,nm
    while lo<hi:
        mid=(lo+hi+1)//2; cnf=CardEnc.atleast(lits=lits,bound=mid+nm,top_id=E.n,encoding=EncType.totalizer)
        S=Cadical153(bootstrap_with=E.cl+cnf.clauses); r=S.solve(); S.delete()
        if r: lo=mid
        else: hi=mid-1
    return lo
for V,X in [(17,(5,10)),(17,(5,6)),(17,(5,6,11)),(17,(5,6,11,12)),(19,(5,6,12)),(19,(4,5,9,10,14,15)),(21,(5,6,11,16)),(21,(5,10,15)),(19,(3,4)),(19,(2,3))]:
    k=sum(1 for x in X if (x+1)%V in X); m=len(X)
    print(f'V={V} z=0 X={X} (pairs {k}): max w(C1)+w(C1^X) = {maxsum(V,0,X)}; Lemma X value V-3-|X| = {V-3-m}; with +k: {V-3-m+k}',flush=True)
