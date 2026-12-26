import pickle,glob,itertools
P={}
for f in glob.glob('tri_*.pkl'):
    m,M,c,Z,bad,cache=pickle.load(open(f,'rb'))
    for (S,p),r in cache.items(): P[p]=r
sg=lambda x:(x>0)-(x<0)
def sig(t):
    b=None
    for u in itertools.permutations(t):
        s=[]
        for x,y in((0,1),(0,2),(1,2)):
            dj=u[x][0]-u[y][0];dk=u[x][1]-u[y][1]
            s+=[sg(dj),sg(dk),sg(dj-dk)]
        s=tuple(s)
        if b is None or s>b[0]: b=(s,u)
    return b
C={}
for p,r in P.items():
    s,u=sig(p); C.setdefault(s,{0:[],1:[]})[int(r)].append(u)
print('signatures',len(C),'mixed',sum(1 for v in C.values() if v[0] and v[1]))
for s,v in sorted(C.items()):
    if v[1]: print([s[i:i+3] for i in(0,3,6)],'bad',len(v[1]),'good',len(v[0]),'ex bad',v[1][0],'ex good',v[0][:3])
