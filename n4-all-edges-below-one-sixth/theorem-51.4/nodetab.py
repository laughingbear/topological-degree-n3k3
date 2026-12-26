# all types of ONE tetrahedron abcd of W: sides (0 ring, 1 negative towards the inside, 2 negative towards the outside), ac, bd (0: negative at f0/f2, 1: at f1/f3), faces (0 glued, 1 border, 2 border with hidden face in the surface)
# which types are impossible in the sign model of sat.py? output: list of keys
import itertools,sys,sat
FC=[(0,1,2),(2,3,0),(3,0,1),(1,2,3)];FE=[(0,1),(2,3),(3,0),(1,2)];FD=[4,4,5,5];EC=[(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
def negs(e,ac,bd,f):
    n=[i for i in FE[f] if e[i]==1]
    if (ac==(f==1) if f<2 else bd==(f==3)): n.append(FD[f])
    return n
def key(e,ac,bd,fs): 
    k=0
    for x in e: k=k*3+x
    k=k*2+ac;k=k*2+bd
    for x in fs: k=k*3+x
    return k
def cases():
    for e in itertools.product(range(3),repeat=4):
        for ac in(0,1):
            for bd in(0,1):
                for fs in itertools.product(range(3),repeat=4):
                    if all(fs): continue
                    ok=True
                    for f in range(4):
                        if not fs[f]: continue
                        m=len(negs(e,ac,bd,f))
                        if m==1 or (m==2 and fs[f]==2): ok=False
                    # a side that is no ring side needs a glued face at it
                    for i,(x,y) in enumerate(((0,2),(0,3),(1,3),(1,2))):
                        if e[i] and fs[x] and fs[y]: ok=False
                    if ok: yield e,ac,bd,fs
def model(e,ac,bd,fs,kindsonly=False,par=False):
    ob=[];sides=[]
    for f in range(4):
        if not fs[f]: continue
        t=FC[f];s='q' if f<2 else 'p';n=negs(e,ac,bd,f)
        kd='5' if not n else 'X' if len(n)==3 else '1:%d'%(set(EC[n[0]])&set(EC[n[1]])).pop()
        ob.append(('T',s,t,kd))
        if fs[f]==2: ob.append(('H',s,t))
    for i in range(4):
        if e[i]==0: ob.append(('S',EC[i]))
    P=sat.Pattern(0,4,[(0,1,2,3)],ob)
    M=sat.Model(P,par,True)
    # signs of the six sides p q x y
    val=[-1 if x!=1 else 1 for x in e]+[1 if ac else -1,-1 if bd else 1]
    for i,(x,y) in enumerate(EC): M.C.append([val[i]*M.L.s(0,1,x+2,y+2)])
    return M
if __name__=='__main__':
    imp=[];n=0;lim=0
    for c in cases():
        M=model(*c);r=M.run(60);n+=1
        assert r!='TIME'
        if r=='IMPOSSIBLE': imp.append(c); lim=max(lim,len(M.learned))
    print('types',n,'impossible',len(imp),'most learned facts',lim,file=sys.stderr)
    for c in imp: print(key(*c),*c[0],c[1],c[2],*c[3])
