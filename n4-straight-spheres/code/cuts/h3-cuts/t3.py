# exact check (whole numbers / fractions): all splits of the plane system and of the pencil, in general position
from lib import *
from fractions import Fraction as Q
import itertools, sys, networkx as nx
def cross(u,v): return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def plane_system(K):
    N=K['N']; e=Q(1,10**4*N**3); P={}
    for i in range(1,N+1):
        P['a',i]=(Q(i),1-e*i*i,Q(1)); P['b',i]=(Q(i),-1+e*i*i,Q(1))
    for k in range(K['m']+1): P['c',k]=(2*k+Q(3,4),e*k*k,Q(1))
    P['o',0]=(Q(1),e*e,Q(0)); return P
def pencil_splits(K):
    N=K['N']; A,B,C,o=K['A'],K['B'],K['C'],K['O']
    seq=[list(A)]
    cur=list(A)
    for c in C[::-1][::2]+C[::-1][1::2]: cur=cur+[c]; seq.append(cur)   # any order of C
    for a in A[::-1]: cur=[x for x in cur if x!=a]; seq.append(cur)
    for b in B[::-1]: cur=cur+[b]; seq.append(cur)
    cur=cur+[o]; seq.append(cur)
    return seq
def splits3(P):
    V=list(P); out=set()
    for u,v in itertools.combinations(V,2):
        w=cross(P[u],P[v]); s={x:dot(w,P[x]) for x in V if x not in (u,v)}
        assert all(s.values()),(u,v)
        pos=frozenset(x for x in s if s[x]>0)
        for extra in ((),(u,),(v,),(u,v)): out.add(pos|set(extra)); 
    V=frozenset(V); out|={V-x for x in out}
    return {x for x in out if x and x!=V}
def cutgraph(K,W,S):
    W=set(W); G=nx.Graph()
    for t in S[2]:
        x=t&W; y=t-W
        if x and y:
            es=[frozenset((p,q)) for p in x for q in y]; assert len(es)==2; G.add_edge(*es)
    return G
if __name__=='__main__':
    for m in range(2,int(sys.argv[1])+1):
        K=build(m,'outer'); info=checksphere(K); T=Test(K['V'],K['F']); S=faces(K['F']); VV=set(K['V'])
        Pp=splits3(plane_system(K)); bad=[W for W in Pp if not T.good(W)]
        pen=pencil_splits(K); badp=[W for W in pen if not T.good(W) or not T.good(VV-set(W))]
        mx=0; conn=None
        if m<=3:
            conn=True
            for W in list(Pp)+[frozenset(w) for w in pen]:
                G=cutgraph(K,W,S)
                if len(G)<4 or not nx.check_planarity(G)[0] or nx.node_connectivity(G)<3: conn=False
        # one closed cycle of triangles a b c ; length
        B1=set(K['B'])|{K['O']}; A1=set(K['A']); C1=set(K['C'])
        G=nx.Graph()
        for f in K['F']:
            if f&A1 and f&B1 and f&C1:
                ts=[frozenset(t) for t in itertools.combinations(f,3) if set(t)&A1 and set(t)&B1 and set(t)&C1]
                assert len(ts)==2; G.add_edge(*ts)
        cyc=(nx.number_connected_components(G),len(G),set(dict(G.degree()).values()))
        best=max(sum(1 for t in K['mem'] if set(t)&W and set(t)-W) for W in Pp)
        print('m',m,'V,E,T,F,members',info,'plane splits',len(Pp),'bad',len(bad),'pencil',len(pen),'bad',len(badp),'3-connected planar',conn,'abc cycle: pieces, length, degrees',cyc,'most members in one cut',best,flush=True)
