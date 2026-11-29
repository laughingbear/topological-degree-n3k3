#!/usr/bin/env python3
"""Standalone exact verifier of a biquadratic non-realisability certificate.   verify_farkas.py model.json cert.json
cert = list of [[k0,k1,i0,i1], weight]: indices of 4-subsets in lexicographic order; claims |det_k0 det_k1| > |det_i0 det_i1|.
Checks (integers/rationals only): every inequality follows from a 3-term Grassmann-Pluecker relation and the signs of the model;
all weights > 0; the weighted sum of the exponent vectors is 0.  Then  prod (|d_k0 d_k1|/|d_i0 d_i1|)^w = 1  contradicts  > 1."""
import sys, json, itertools
from fractions import Fraction
J=json.load(open(sys.argv[1])); L=J["chi"] if isinstance(J,dict) else J
chi={tuple(k):v for k,v in L}; V=max(max(k) for k in chi)+1
subs=list(itertools.combinations(range(V),4)); assert set(subs)==set(chi)
def sign_of(t):                      # sign of det with rows in the order t
    inv=sum(1 for i in range(4) for j in range(i+1,4) if t[i]>t[j]); return chi[tuple(sorted(t))]*(-1)**inv
cert=json.load(open(sys.argv[2])); tot={}; n=0
for (k0,k1,i0,i1),w in cert:
    w=Fraction(w); assert w>0
    K0,K1,I0,I1=(set(subs[x]) for x in (k0,k1,i0,i1))
    six=K0|K1; assert len(six)==6 and I0|I1==six
    pq=K0&K1; assert len(pq)==2 and I0&I1==pq
    p,q=sorted(pq); a,b,c,d=sorted(six-pq)
    terms=[((p,q,a,b),(p,q,c,d),1),((p,q,a,c),(p,q,b,d),-1),((p,q,a,d),(p,q,b,c),1)]   # t1+t2+t3=0
    def which(X,Y): return [i for i,(x,y,e) in enumerate(terms) if {frozenset(x),frozenset(y)}=={frozenset(X),frozenset(Y)}][0]
    tk=which(K0,K1); ti=which(I0,I1); assert tk!=ti
    s=[sign_of(x)*sign_of(y)*e for x,y,e in terms]
    assert s.count(s[tk])==1, "big term must be the one whose sign is alone"
    for x,e in ((k0,1),(k1,1),(i0,-1),(i1,-1)): tot[x]=tot.get(x,0)+e*w
    n+=1
assert all(v==0 for v in tot.values())
print(f"VERIFIED: {n} valid biquadratic inequalities, positive rational weights, exponent sum identically 0  =>  the sign pattern in {sys.argv[1].split('/')[-1]} has no realisation by real vectors")
