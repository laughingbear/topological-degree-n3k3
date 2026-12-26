# B391: list 2 inside the honeycomb (a = A-3 only, it uses the two turn members at X_A).
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from honey import walk
L2=[('q','y4','z1'),('r','y3','z2'),('p','y4','z3'),('q','y2','z4'),('r','y1','z5'),('p','y2','z6')]
names=['p','q','r','y1','y2','y3','y4','z1','z2','z3','z4','z5','z6']
ok=True
for R in (4,5,6):
    for A in range(4,9):
        path,mem,B,C,s=walk(A,R); pos={t:i+1 for i,t in enumerate(mem)}
        six=[(A-1,B-A+2,1),(A,B-A,2),(A-3,B-A+2,3),(A-1,B-A-2,5),(A,B-A-4,6),(A-3,B-A-2,7)]
        g=lambda t:(t[0]-1,A+t[1]-1,A+B+t[2]-1)
        inorder=all(t in pos for t in six) and all(pos[six[i]]<pos[six[i+1]] for i in range(5))
        # 13 corners: the 11 used ones plus Y_(B-A+1)... list 2 has y3 unused? no: every name is used except those listed below
        used=sorted(set(x for t in six for x in g(t)))
        # list 2 uses p,q,r,y1,y2,y3,y4,z1..z6 = 13 names, all used: check renaming
        ren=len(used)==13 and [tuple(names[used.index(x)] for x in g(t)) for t in six]==L2
        ok&=inorder and ren
        print('A=%d R=%d: list 2 (a=A-3) in walk order: %s, renaming = list 2: %s, positions %s'%(A,R,inorder,ren,[pos.get(t) for t in six]))
print('ALL OK' if ok else 'SOME FAILED')
