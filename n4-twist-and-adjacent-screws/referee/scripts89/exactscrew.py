"""Exact degeneracy of the record screw R_V = screw(V; V/2-1, V/2-2) and the moment polygon M_V.
Real 4x4 minor of vertices (u_i, v_i) in C^2 = R^4 equals a nonzero constant times det[u_i, conj u_i, v_i, conj v_i].
For M_V: u = z, v = z^2 with z = w^j, w = e^{2 pi i/V}: det[z, z^-1, z^2, z^-2]; multiplying row i by z_i^2 gives
det[z^3, z, z^4, 1] = +-Vandermonde(z) * s_{(1,1)}(z) = +-Vandermonde * e_2(z).  So for distinct z: minor = 0 <=> e_2 = 0.
For R_V: z^{V/2} = (-1)^j, so R_V vertex j = (-1)^j * (conj z, conj z^2) (rows scale by +-1, conj is a fixed linear map),
hence R_V minors = +- (const) * M_V minors on the same index set.  e_2 = sum_{a<b} w^{j_a+j_b} is tested for being exactly 0
in Q(w) by reducing sum_m c_m x^m modulo the cyclotomic polynomial Phi_V (exact integers)."""
import itertools, sys, json
def polydiv_exact(a,b):  # integer polys, low->high, b monic
    a=a[:]; q=[0]*(max(len(a)-len(b)+1,1))
    for i in range(len(a)-len(b),-1,-1):
        c=a[i+len(b)-1]; q[i]=c
        for k in range(len(b)): a[i+k]-=c*b[k]
    while len(q)>1 and q[-1]==0: q.pop()
    return q,a
cyc={}
def Phi(n):
    if n in cyc: return cyc[n]
    p=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            p,r=polydiv_exact(p,Phi(d)); assert not any(r)
    cyc[n]=p; return p
def reducer(V):
    P=Phi(V); d=len(P)-1; vecs=[]
    for m in range(V):
        a=[0]*m+[1]
        if m>=d: _,a=polydiv_exact(a,P)
        a=(a+[0]*d)[:d]; vecs.append(tuple(a))
    return vecs
def zero_quads(V):
    R=reducer(V); d=len(R[0]); Z=[]
    for q in itertools.combinations(range(V),4):
        s=[0]*d
        for a,b in itertools.combinations(q,2):
            for t,c in enumerate(R[(a+b)%V]): s[t]+=c
        if not any(s): Z.append(q)
    return Z
if __name__=='__main__':
    out={}
    for V in range(8,41,2):
        Z=zero_quads(V); out[V]=Z
        types={}
        for q in Z:
            g=tuple(sorted(((q[(i+1)%4]-q[i])%V) for i in range(4)))
            types[g]=types.get(g,0)+1
        print(V,'V mod 4 =',V%4,'zero minors:',len(Z),'gap-multisets:',types,flush=True)
    json.dump({str(k):v for k,v in out.items()},open('exact_zero_quads.json','w'))
