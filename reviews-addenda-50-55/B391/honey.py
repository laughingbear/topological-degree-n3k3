# B391: honeycomb walk from the rule in cp-break/REPORT.md, written from the text only.
# groups X_1..X_A, Y_1..Y_B, Z_1..Z_C, C=2R-1, B=A+C, s=A+C+2. Central triangle (a,b,c), a+b+c in {s,s+1}.
import itertools, sys
def walk(A,R):
    C=2*R-1; B=A+C; s=A+C+2
    a,b,c=1,B,1
    path=[(a,b,c)]
    def step(da,db,dc):
        nonlocal a,b,c
        a+=da;b+=db;c+=dc
        assert 1<=a<=A and 1<=b<=B and 1<=c<=C, (A,R,a,b,c)
        assert a+b+c in (s,s+1), (A,R,a,b,c)
        path.append((a,b,c))
    forward=True
    while True:
        if forward:
            # steps +a, -b alternately until a=A with sum s
            while not (a==A and a+b+c==s):
                if a+b+c==s: step(1,0,0)
                else: step(0,-1,0)
        else:
            while not (a==1 and a+b+c==s):
                if a+b+c==s+1: step(-1,0,0)
                else: step(0,1,0)
        if c==C: break
        step(0,0,1); step(0,-1,0); step(0,0,1)
        forward=not forward
    members=[t for t in path if sum(t)==s]
    return path,members,B,C,s

LIST1=[('q','y4','z1'),('r','y3','z1'),('p','y4','z2'),('q','y2','z3'),('r','y1','z3'),('p','y2','z4')]
allok=True
for R in range(1,7):
    for A in range(2,9):
        path,mem,B,C,s=walk(A,R)
        n=len(mem)
        okcount = n==A*R+(R+1)//2-1
        # no two members share two of a,b,c
        okpair=all(sum(x==y for x,y in zip(t,u))<2 for t,u in itertools.combinations(mem,2))
        # path has no repeated triple
        okpath=len(set(path))==len(path)
        line='A=%d R=%d m=%d members=%d count-formula=%s pairs-ok=%s'%(A,R,2*A+4*R-2,n,okcount,okpair)
        if not(okcount and okpair and okpath): allok=False
        if R>=4 and A>=4:
            pos={t:i for i,t in enumerate(mem)}
            good=0; goodlit=0
            for a in range(1,A-2):
                for name,b in (('rep',B-1-a),('lit',A+6-a)):
                    six=[(a+2,b,1),(a+3,b-1,1),(a,b,3),(a+2,b-4,5),(a+3,b-5,5),(a,b-4,7)]
                    inlist=all(t in pos for t in six)
                    ordered=inlist and all(pos[six[i]]<pos[six[i+1]] for i in range(5))
                    if name=='lit': goodlit+=ordered; continue
                    # renaming: global cyclic index X:0..A-1, Y:A..A+B-1, Z:A+B..
                    g=lambda t:(t[0]-1, A+t[1]-1, A+B+t[2]-1)
                    corners=sorted(set(x for t in six for x in g(t)))
                    names=['p','q','r','y1','y2','y3','y4','z1','z2','z3','z4']
                    ren=len(corners)==11 and [tuple(names[corners.index(x)] for x in g(t)) for t in six]==LIST1
                    good+= (ordered and ren)
            line+=' | six-lists a=1..%d: in walk order & = list 1 (b=B-1-a): %d of %d ; with literal b=A+6-a: %d of %d'%(A-3,good,A-3,goodlit,A-3)
            if good!=A-3: allok=False
        print(line)
print('ALL OK' if allok else 'SOME CHECK FAILED')
# compare with the builder's file indices for A=4,R=4
path,mem,B,C,s=walk(4,4)
g=lambda t:[t[0]-1, 4+t[1]-1, 4+B+t[2]-1]
print('A=4,R=4 members in walk order (global indices):',[g(t) for t in mem])
