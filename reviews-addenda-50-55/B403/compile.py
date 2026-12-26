# patterns -> items for the DP. L-frame: corners 0..3 = a,b,c,d ; ac = Q diagonal, bd = P diagonal; parent face abc, parent diagonal ab
import sys,itertools
from parse import load
FACES=[(0,1,2),(0,2,3),(0,1,3),(1,2,3)]  # abc(q) acd(q) abd(p) bcd(p)
FI={frozenset(f):i for i,f in enumerate(FACES)}
SID={frozenset(s):i for i,s in enumerate([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])}
def compile_(L,out):
    bits=[];bidx={}
    items=[]
    for P in L:
        T=P['T'];rho=P['rho']
        fm={}
        for i,t in enumerate(T):
            for f in itertools.combinations(t,3): fm.setdefault(frozenset(f),[]).append(i)
        nb={i:{} for i in range(len(T))}
        for f,v in fm.items():
            if len(v)==2: nb[v[0]][f]=v[1];nb[v[1]][f]=v[0]
        for i in nb:
            for f,j in nb[i].items():
                for dl in range(rho): bidx[(P['id'],i,j,dl)]=len(bits);bits.append((P['id'],i,j,dl,rho))
        kc={}
        for f,t,k,su in P['tri']:
            o=kc.setdefault(frozenset(t),[]);o.append((f,k,su))
        for y,t in enumerate(T):
            A,B,Cc,D=t
            for perm in [(0,1,2,3),(1,2,3,0),(2,3,0,1),(3,0,1,2),(3,2,1,0),(2,1,0,3),(1,0,3,2),(0,3,2,1)]:
                Lc=[t[i] for i in perm]  # Lc[x] = pattern corner at L-corner x
                swap=frozenset((Lc[0],Lc[2]))!=frozenset((A,Cc))
                pos={c:i for i,c in enumerate(Lc)}
                conds=[];gluedup=None;ok=True;kids=[]
                ringmask=0
                for r in P['ring']:
                    if r<=set(t): ringmask|=1<<SID[frozenset(pos[x] for x in r)]
                for fi,f in enumerate(FACES):
                    pf=frozenset(Lc[x] for x in f)
                    if pf in nb[y]:
                        z=nb[y][pf]; zt=T[z]
                        # z's diagonal on pf
                        zd=[set((zt[0],zt[2])),set((zt[1],zt[3]))];zd=[x for x in zd if x<=pf][0]
                        zdL=frozenset(pos[x] for x in zd)
                        if fi==0:
                            gluedup=z
                            if zdL!=frozenset((0,1)): ok=False
                            conds.append(('U',))
                        else:
                            conds.append(('S',z,SID[zdL]));kids.append(fi)
                    elif pf in kc:
                        mask=127 # bits:5s 5i Xs Xi 1@corner0,1,2 of FACES[fi]
                        for (k,kk,su) in kc[pf]:
                            m=0
                            if kk in('*','5'): m|=3
                            if kk in('*','X'): m|=12
                            if kk=='*': m|=112
                            if kk.startswith('1:'): m|=16<<[Lc[x] for x in f].index(int(kk[2:]))
                            if su: m&=1|4
                            mask&=m
                            # check fan name
                            kindL='q' if fi<2 else 'p'
                            assert (k==kindL)!=swap,(P['id'],k,kindL,swap)
                        conds.append(('K',mask))
                    else: conds.append(('F',))
                if not ok: continue
                for Dm in range(rho):
                    def emit(typ,outb,lim):
                        rem=lim-Dm
                        if rem<0: return
                        for sp in itertools.product(range(rho),repeat=len(kids)):
                            if kids and sum(sp)!=rem: continue
                            c=[];it=iter(sp)
                            for fi,cc in enumerate(conds):
                                if cc[0]=='S': c.append(('S',bidx[(P['id'],y,cc[1],next(it))],cc[2]))
                                else: c.append(cc)
                            items.append((typ,outb,Dm,ringmask,c))
                    if gluedup is not None:
                        for dl in range(rho): emit(0,bidx[(P['id'],gluedup,y,dl)],dl)
                    else: emit(1,-1,rho-1)
    uniq=[];seen=set()
    for x in items:
        k=(x[0],x[1],x[2],x[3],tuple(x[4]))
        if k not in seen: seen.add(k);uniq.append(x)
    with open(out,'w') as f:
        print(len(bits),file=f)
        for b in bits: print(b[3],b[4],file=f)
        print(len(uniq),file=f)
        for typ,o,Dm,rm,c in uniq:
            s=[typ,o,Dm,rm]
            for x in c:
                if x[0]=='U': s+=[0,0,0]
                if x[0]=='F': s+=[1,0,0]
                if x[0]=='K': s+=[2,x[1],0]
                if x[0]=='S': s+=[3,x[1],x[2]]
            print(*s,file=f)
    print('bits',len(bits),'items',len(uniq))
if __name__=='__main__':
    L=load()
    if len(sys.argv)>2: 
        if sys.argv[2]=='none': L=[]
        else: L=[P for P in L if str(P['id']) not in sys.argv[2].split(',')]
    compile_(L,sys.argv[1])
