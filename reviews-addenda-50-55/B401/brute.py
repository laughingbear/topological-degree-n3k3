"""small-degree brute force for (H), only clean border triangles: polygons, not trees of labels.  python3 brute.py FILE.pat weights.json k [bound]
Every star of degree k: set of k-3 tetrahedra (4-subsets of the k-gon) forming the ball; a sign for every inner side; signs p+t,q+t on glued triangles;
kinds and hidden bits on border triangles; least damage that excuses all occurrences.  Own matcher: corner maps, not local tables."""
import sys,json,itertools as I
from fractions import Fraction as Fr
import numpy as np
from signmodel import read_patterns,Geo
TAB=np.fromfile('table.bin',np.uint8).reshape(81,16384)
FACE=[(0,1,2),(2,3,0),(1,2,3),(3,0,1)]
def balls(k):
    """all sets of tetrahedra: start from the edge-free polygon by recursion over trees: node tuples (a,b,c,d), ac = q-side"""
    out=set()
    def cyc(a,b,c): return (b-a)%k<(c-a)%k   # a,b,c in circular order
    def grow(nodes,openf):
        # openf: list of free faces; expand by gluing until all k corners used
        used=set(x for n in nodes for x in n)
        if len(nodes)==k-3:
            if len(used)==k: out.add(frozenset(canon(n) for n in nodes))
            return
        for n in nodes:
            for f in range(4):
                t=[n[i] for i in FACE[f]]
                if sum(set(t)<=set(m) for m in nodes)>1: continue
                x,y,z=t                    # circular order x<y<z, diagonal xz of this fan; new corner in arc xy or yz
                for (u,v,w) in ((x,y,z),(y,z,x)):   # new corner e in the arc u->v ; the third corner w
                    e=(u+1)%k
                    while e!=v:
                        if e not in used:
                            # new tetrahedron u,e,v,w circular ; its diagonal uv belongs to the OTHER fan
                            new=(u,e,v,w) if f>=2 else (e,v,w,u)   # q-side first
                            N=nodes+[new]
                            if ok(N): 
                                key=frozenset(canon(m) for m in N)
                                if key not in seen: seen.add(key);grow(N,None)
                        e=(e+1)%k
    def canon(n): return min(n,(n[2],n[3],n[0],n[1]))
    def ok(N): # sides consistent: no pair is a diagonal of both fans, circular nesting of sides
        dq=[frozenset((n[0],n[2])) for n in N];dp=[frozenset((n[1],n[3])) for n in N]
        if set(dq)&set(dp) or len(set(dq))<len(dq) or len(set(dp))<len(dp): return False
        def cross(D):
            for a,b in I.combinations(D,2):
                (a1,a2),b_=sorted(a),sorted(b)
                if a&b: continue
                if (a1<b_[0]<a2)!=(a1<b_[1]<a2): return True
            return False
        return not cross(dq) and not cross(dp)
    seen=set()
    for q in I.combinations(range(k),4):
        for n in (q,q[1:]+q[:1]): grow([n],None)
    return out
def stars(k,w,bound,maxd=2):
    """yield (weight, nodes, glued signs, border dict) with weight - c0 <= bound; types allowed with the least damage in the table"""
    W5={(1,1):w['m'],(1,0):w['u'],(2,1):w['a1'],(2,0):w['a2'],(3,1):w['bs'],(3,0):w['bi']}
    for B in balls(k):
        N=sorted(B);faces={}
        for i,n in enumerate(N):
            for f in range(4): faces.setdefault(frozenset(n[j] for j in FACE[f]),[]).append((i,f))
        glued=[t for t,l in faces.items() if len(l)==2];border=[t for t,l in faces.items() if len(l)==1]
        inner=sorted(set(frozenset((n[0],n[2])) for n in N)|set(frozenset((n[1],n[3])) for n in N),key=sorted)
        assert len(inner)==2*(k-3) and len(glued)==k-4
        # sign of side xy (x<y) as seen from a corner z: sg if x<z<y else -sg ; ring sides +
        for bits in I.product((1,-1),repeat=len(inner)):
            sd=dict(zip(inner,bits))
            def see(x,y,z):
                s=frozenset((x,y))
                if s not in sd:
                    assert abs(x-y) in (1,k-1);return 1
                return sd[s]*(1 if min(x,y)<z<max(x,y) else -1)
            opts=[];good=True
            for t in border:
                x,y,z=sorted(t);v={x:see(y,z,x),y:see(x,z,y),z:see(x,y,z)};inn=sum(frozenset(s) in sd for s in I.combinations(t,2));kq=faces[t][0][1]<2;L=[]
                pos=[c for c in t if v[c]>0]
                if len(pos)==3: L+=[('5',0,3,w5(W5,inn,0)),('5',1,3,w5(W5,inn,1))]
                elif len(pos)==0:
                    if inn==3: L+=[('X',0,2 if kq else 1,w['h']),('X',1,2 if kq else 1,w['Xb'])]
                elif len(pos)==1:
                    c=pos[0]
                    if all(frozenset((c,o)) in sd for o in t if o!=c): L.append(('1:%d'%c,0,0,w['b2'] if inn==3 else w['M']))
                if not L: good=False;break
                opts.append(L)
            if not good: continue
            mins=[min(o[3] for o in L) for L in opts];rest=[sum(mins[i:]) for i in range(len(mins)+1)]
            def rec(i,acc,cur):
                if acc+rest[i]-w['c0']>bound: return
                if i==len(opts): yield acc,list(cur);return
                for o in opts[i]:
                    cur.append(o);yield from rec(i+1,acc+o[3],cur);cur.pop()
            for acc,ch in rec(0,Fr(0),[]):
                bd=dict(zip(border,ch))
                for gs in I.product(range(4),repeat=len(glued)):
                    gd=dict(zip(glued,gs));ok=True;need=[]
                    for i,n in enumerate(N):
                        a,b,c,d=n;bt=0
                        for j,s in enumerate((see(a,b,c),see(b,c,d),see(c,d,a),see(d,a,b),see(a,c,b),see(b,d,a))): bt|=(s>0)<<j
                        st=0
                        for f in range(4):
                            t=frozenset(n[j] for j in FACE[f])
                            if t in bd: st+=3**f*(1+bd[t][1]);pq=bd[t][2]
                            else: pq=gd[t]
                            bt|=(pq&1)<<(6+f)|(pq>>1)<<(10+f)
                        e=TAB[st,bt]
                        if e>=3: ok=False;break
                        need.append(int(e))
                    if ok: yield acc,N,bd,gd,need
def w5(W,i,h): return W[(i,h)]
class Matcher:
    def __init__(s,P): s.P=[(pt,Geo(pt)) for pt in P];s.cache={}
    def struct(s,k,N):
        """occurrences by shape: list (pattern geo, corner map, swap, node indices)"""
        key=tuple(N)
        if key in s.cache: return s.cache[key]
        s.cache={};out=[];dq={frozenset(n):frozenset((n[0],n[2])) for n in N};ix={frozenset(n):i for i,n in enumerate(N)}
        fc={}
        for n in N:
            for f in range(4): fc[frozenset(n[j] for j in FACE[f])]=fc.get(frozenset(n[j] for j in FACE[f]),0)+1
        for pt,g in s.P:
            if pt.n>k or len(pt.nodes)>len(N): continue
            for sub in I.combinations(range(k),pt.n):
                for r in range(pt.n):
                    for rev in (1,-1):
                        m=(sub[r:]+sub[:r])[::rev]
                        for sw in (0,1):
                            idx=[]
                            for nd in pt.nodes:
                                T=frozenset(m[i] for i in nd)
                                dd=frozenset((m[nd[0]],m[nd[2]])) if not sw else frozenset((m[nd[1]],m[nd[3]]))
                                if dq.get(T)!=dd: break
                                idx.append(ix[T])
                            else:
                                if not all(fc.get(frozenset(m[i] for i in t))==1 for (e,t) in g.clean): continue
                                if not all(abs(m[a]-m[b]) in (1,k-1) for a,b in map(tuple,g.ringsides)): continue
                                out.append((pt,g,m,sw,idx))
        s.cache[key]=out;return out
    def occ(s,k,N,bd):
        r=[]
        for pt,g,m,sw,idx in s.struct(k,N):
            ok=True
            for (e,t),K in g.clean.items():
                T=frozenset(m[i] for i in t);kd,h,_,_=bd[T]
                K2={('1:%d'%m[int(x[2:])] if x[0]=='1' else x) for x in K}
                if kd not in K2 or (not h and (t|{e}) in g.surf): ok=False;break
            if ok: r.append((pt.id,pt.rho,idx))
        return r
def least_damage(n,occ,need,cap=3):
    if not occ and not any(need): return 0
    for tot in range(0,cap*3+1):
        for D in I.product(range(0,3),repeat=n):
            if sum(D)==tot and all(D[i]>=need[i] for i in range(n)) and all(sum(D[i] for i in ix)>=rho for _,rho,ix in occ): return tot
    return 99
if __name__=='__main__':
    P=read_patterns(sys.argv[1]);w={a:Fr(b) for a,b in json.load(open(sys.argv[2])).items()};k=int(sys.argv[3]);bound=Fr(sys.argv[4]) if len(sys.argv)>4 else Fr(1)
    M=Matcher(P);best=None;cnt=0;exc=0
    print('degree',k,'balls',len(balls(k)))
    for acc,N,bd,gd,need in stars(k,w,bound):
        cnt+=1;t=acc-w['c0']
        if best is not None and t>=best[0]: continue
        o=M.occ(k,N,bd);exc+=bool(o);d=least_damage(len(N),o,need)
        if best is None or t+d<best[0]: best=(t+d,d,N,o)
    print('stars with weight below the bound',cnt,'with a pattern (among those tested)',exc,'\nminimal total',best and (str(best[0]),'damage',best[1],best[2],[x[0] for x in best[3]]))
