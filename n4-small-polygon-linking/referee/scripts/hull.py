import json,sys; sys.path.insert(0,'.')
from lk import *
from itertools import combinations
d=json.load(open('../in/pentagon_family.json'))
A=[tuple(F(x) for x in v) for v in d['A']]
def o(a,b,c,e): return sgn(det3(sub(b,a),sub(c,a),sub(e,a)))
# all 4-subsets nondegenerate?
print('4-subset orientations',[o(*[A[i] for i in S]) for S in combinations(range(5),4)])
# hull faces: triples with all other points on one side
faces=[]
for S in combinations(range(5),3):
    sides=set(o(A[S[0]],A[S[1]],A[S[2]],A[k]) for k in range(5) if k not in S)
    if len(sides)==1: faces.append(S)
print('hull faces (0-idx)',faces, len(faces))
edges=set()
for f in faces:
    for e in combinations(f,2): edges.add(e)
print('hull edges',sorted(edges),len(edges))
print('non-hull pairs',[e for e in combinations(range(5),2) if e not in edges])
inside=[k for k in range(5) if len(set(o(A[S[0]],A[S[1]],A[S[2]],A[k]) for S in faces if k not in S))==0]
deg={k:sum(k in e for e in edges) for k in range(5)}
print('vertex hull degree',deg)
Aed=[(i,(i+1)%5) for i in range(5)]
print('A edges not on hull', [e for e in Aed if tuple(sorted(e)) not in edges])
