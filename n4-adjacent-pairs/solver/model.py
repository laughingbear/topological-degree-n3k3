# 1) exact check on real maps of the "facet-sign model" of a fan slot:
#    slot (j,j+1) of y covers  <=>  p = q = tau_{j+1} = -tau_j,  p = s{y-1,y,j,j+1}, q = s{y,y+1,j,j+1}, tau_k = sign det(C_{y-1},C_y,C_k,C_{y+1})
# 2) one-fan two-map bound beta(y,X) by dynamic programming in that model, for every X (neighbours of y allowed)
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-sparse-and-V14', 'solver'))
import itertools, random, sys
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def det(M):
    a,b,c,d=M; return a[0]*det3(b[1:],c[1:],d[1:])-b[0]*det3(a[1:],c[1:],d[1:])+c[0]*det3(a[1:],b[1:],d[1:])-d[0]*det3(a[1:],b[1:],c[1:])
sg=lambda x:(x>0)-(x<0)
def check_model(trials, rng):
    n=bad=0
    for _ in range(trials):
        V=rng.randint(6,13); C=[[rng.randint(-30,30) for _ in range(4)] for _ in range(V)]
        for y in range(V):
            a,q_=(y-1)%V,(y+1)%V; tau={k:sg(det([C[a],C[y],C[k],C[q_]])) for k in range(V) if k not in (a,y,q_)}
            if 0 in tau.values(): break
            for i in range(2,V-2):
                j,j1=(y+i)%V,(y+i+1)%V
                D=det([C[a],C[y],C[j],C[j1]]); Q=det([C[y],C[q_],C[j],C[j1]])
                if D==0 or Q==0: continue
                t=[-x for x in C[q_]]
                co=[det([t,C[y],C[j],C[j1]])*D,det([C[a],C[y],t,C[j1]])*D,det([C[a],C[y],C[j],t])*D]
                cover=all(c>0 for c in co); p=sg(D); q=sg(Q)
                model=(p==q==tau[j1]==-tau[j]); n+=1
                if cover!=model: bad+=1
    return n,bad
def beta(V, X, y=0):
    """max over the facet-sign model of w_y(C)+w_y(C^(X)); path vertices k=1..m <-> y+1+k; private signs p,q per slot"""
    m=V-3; eps=lambda v: -1 if (v%V) in X else 1
    ze,et=eps(y-1),eps(y+1); e=[eps(y+1+k) for k in range(1,m+1)]
    def gain(i,a,b):
        best=0
        for p in (1,-1):
            for q in (1,-1):
                c = p if (p==q==b==-a) else 0
                p2=p*ze*e[i]*e[i+1]; q2=q*et*e[i]*e[i+1]; a2=a*ze*et*e[i]; b2=b*ze*et*e[i+1]
                c2 = p2 if (p2==q2==b2==-a2) else 0
                best=max(best,c+c2)
        return best
    dp={1:0,-1:0}
    for i in range(m-1):
        dp={b:max(dp[a]+gain(i,a,b) for a in (1,-1)) for b in (1,-1)}
    return max(dp.values())
if __name__=="__main__":
    rng=random.Random(1); print('model check (slots, mismatches):',check_model(400,rng))
# beta(V, X): the exact maximum of w_y(C) + w_y(C^(X)) over the slot model of Lemma M (y = 0, X = set of other vertices).
# For y+-1 not in X and X non-empty it equals V-3-blocks(X); for X empty it is 2b.
