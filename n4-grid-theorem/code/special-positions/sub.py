# greedy: smallest set of cells with A on a line that the search cannot realise
import opt,numpy as np,sys,time,random
def fam(cells):
    lab={};mem=[]
    def L(x): return lab.setdefault(x,len(lab))
    for j,k in cells: mem.append((L(('a',j-k)),L(('b',j)),L(('c',k))))
    return lab,mem
def feas(cells,kind,tries,steps=3000,seed0=0):
    lm=fam(cells);old=opt.grid;opt.grid=lambda p,m:lm
    try:
        bl=1e9
        for s in range(tries):
            X,mem,lab,L,nb=opt.run(0,0,opt.MASK[kind],seed0+s,steps);bl=min(bl,L)
            if L<1 or nb<=2:
                b,mn=opt.lpcheck(X,mem)
                if b==0: return True,X,L
        return False,None,bl
    finally: opt.grid=old
if __name__=='__main__':
    kind=sys.argv[1];M=int(sys.argv[2]);tries=int(sys.argv[3]);random.seed(int(sys.argv[4]))
    cells=[(j,k) for j in range(M) for k in range(M)]
    order=cells[:];random.shuffle(order);t0=time.time()
    for c in order:
        d=[x for x in cells if x!=c]
        f,X,L=feas(d,kind,tries)
        print(c,'removable' if not f else 'NEEDED','loss %.3g'%L,'%.0fs'%(time.time()-t0),flush=True)
        if not f: cells=d
    print('CORE',len(cells));print('\n'.join(''.join('x' if (j,k) in cells else '.' for k in range(M)) for j in range(M)))
