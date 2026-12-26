# B391: own forcing engine for Rules 1-3 (no solver). Checks (i) the hand proof A-F step by step,
# (ii) plain forcing to a fixpoint for lists 1 and 2 and for some other orders of the six times.
import itertools, sys
N1=['p','q','r','y1','y2','y3','y4','z1','z2','z3','z4']
L1=[('q','y4','z1'),('r','y3','z1'),('p','y4','z2'),('q','y2','z3'),('r','y1','z3'),('p','y2','z4')]
N2=['p','q','r','y1','y2','y3','y4','z1','z2','z3','z4','z5','z6']
L2=[('q','y4','z1'),('r','y3','z2'),('p','y4','z3'),('q','y2','z4'),('r','y1','z5'),('p','y2','z6')]

class Contra(Exception): pass
class Eng:
    def __init__(s,names): s.names=names; s.ix={n:i for i,n in enumerate(names)}; s.st={}
    def Q(s,*c): return tuple(sorted(c,key=lambda n:s.ix[n]))
    def dval(s,Q,pair):  # 0 if pair = Q0-Q2, 1 if Q1-Q3
        pair=set(pair)
        if pair=={Q[0],Q[2]}: return 0
        if pair=={Q[1],Q[3]}: return 1
        raise Exception('not a diagonal %r of %r'%(pair,Q))
    def setd(s,Q,t,v):
        k=(Q,t)
        if k in s.st:
            if s.st[k]!=v: raise Contra('%r at %d'%(Q,t))
            return False
        s.st[k]=v; return True
    def member(s,tri,t):   # Rule 2 for all k
        for k in s.names:
            if k in tri: continue
            Q=s.Q(*tri,k)
            other=[x for x in Q if x!=k]   # diagonal not ending at k = the pair opposite... 
            i=Q.index(k); opp=Q[(i+2)%4]
            pair=[x for x in Q if x not in (k,opp)]
            s.setd(Q,t,s.dval(Q,pair))
    def fans(s,S):  # S cyclic 5-tuple; for each apex v: dict quad->value for the 4 quads containing v
        out=[]
        for v in S:
            pat={}
            for w in S:
                if w==v: continue
                Q=tuple(x for x in S if x!=w); i=Q.index(v)
                pat[Q]=s.dval(Q,(v,Q[(i+2)%4]))
            out.append((v,pat))
        return out
    def pent(s,S,t):  # returns (changed, list of apexes still possible)
        S=s.Q(*S) if len(S)==5 else S
        S=tuple(sorted(S,key=lambda n:s.ix[n]))
        quads=[tuple(x for x in S if x!=w) for w in S]
        live=[(v,p) for v,p in s.fans(S) if all(s.st.get((Q,t),p[Q])==p[Q] for Q in p)]
        if not live: raise Contra('pentagon %r at %d: no fan fits'%(S,t))
        ch=False
        for Q in quads:
            vals=set(p.get(Q,'free') for v,p in live)
            if len(vals)==1 and 'free' not in vals: ch|=s.setd(Q,t,vals.pop())
        return ch,[v for v,p in live]
    def one(s,Q,T=6):
        known=[(t,s.st[(Q,t)]) for t in range(1,T+1) if (Q,t) in s.st]
        seqs=[q for q in ([a]*i+[1-a]*(T-i) for a in (0,1) for i in range(T+1)) if all(q[t-1]==v for t,v in known)]
        if not seqs: raise Contra('quad %r changes twice'%(Q,))
        ch=False
        for t in range(1,T+1):
            vals=set(q[t-1] for q in seqs)
            if len(vals)==1: ch|=s.setd(Q,t,vals.pop())
        return ch
    def show(s,Q,t):
        v=s.st.get((Q,t)); 
        return '?' if v is None else ('%s-%s'%(Q[0],Q[2]) if v==0 else '%s-%s'%(Q[1],Q[3]))

def fixpoint(names,members,order):
    # members[i] is a lower face at time order[i] (order = permutation of 1..6)
    e=Eng(names)
    try:
        for tri,t in zip(members,order): e.member(tri,t)
        rounds=0
        while True:
            rounds+=1; ch=False
            for S in itertools.combinations(names,5):
                for t in range(1,7): ch|=e.pent(S,t)[0]
            for Q in itertools.combinations(names,4): ch|=e.one(Q)
            if not ch: return 'no contradiction by forcing (%d rounds, %d states fixed)'%(rounds,len(e.st))
    except Contra as x: return 'CONTRADICTION by forcing: '+str(x)

if __name__=='__main__':
    print('== hand proof A-F for list 1, each step with the named pentagon only ==')
    e=Eng(N1)
    for i,tri in enumerate(L1): e.member(tri,i+1)
    def P(S,t,expect_apex,Qs):
        ch,live=e.pent(S,t)
        print('  pentagon %s at t%d: fans left %s (expected %s) %s'%(','.join(e.Q(*S)),t,live,expect_apex,'OK' if live==expect_apex else 'DIFFERENT'))
        for Q,dg in Qs:
            Q=e.Q(*Q); print('     (%s) at t%d: %s (text says %s) %s'%(','.join(Q),t,e.show(Q,t),dg,'OK' if e.show(Q,t) in (dg,'-'.join(dg.split('-')[::-1])) else 'DIFFERENT'))
    def O(Q,t,dg):
        Q=e.Q(*Q); e.one(Q); print('     one change (%s): %s  => at t%d %s (text says %s)'%(','.join(Q),' '.join('t%d:%s'%(u,e.show(Q,u)) for u in range(1,7)),t,e.show(Q,t),dg))
    print('A'); P(('q','r','y3','y4','z1'),2,['z1'],[(('q','r','y4','z1'),'r-z1')]); print('     M1 gives (q,r,y4,z1) at t1:',e.show(e.Q('q','r','y4','z1'),1)); O(('q','r','y4','z1'),3,'r-z1')
    print('B'); print('     M4 gives (q,r,y2,z3) at t4:',e.show(e.Q('q','r','y2','z3'),4)); P(('q','r','y1','y2','z3'),5,['z3'],[(('q','r','y2','z3'),'r-z3')]); O(('q','r','y2','z3'),6,'r-z3')
    print('C'); P(('p','r','y2','z3','z4'),6,['y2'],[(('p','r','y2','z3'),'p-y2')]); P(('p','q','r','y2','z3'),6,['p'],[(('p','q','r','z3'),'p-r')])
    print('D'); P(('p','q','r','y2','z3'),4,['q'],[(('p','q','r','z3'),'q-z3')]); O(('p','q','r','z3'),3,'q-z3')
    print('E'); P(('p','r','y4','z1','z2'),3,['y4'],[(('r','y4','z1','z2'),'y4-z2')]); P(('q','r','y4','z1','z2'),3,['z2'],[(('q','r','y4','z2'),'r-z2')])
    P(('p','q','r','y4','z2'),3,['p'],[(('p','q','r','z2'),'p-r')]); P(('p','q','y4','z2','z3'),3,['p'],[(('p','q','z2','z3'),'p-z2')])
    print('F')
    S=('p','q','r','z2','z3')
    for v,pat in e.fans(S):
        bad=[(Q,e.show(Q,3)) for Q in pat if (Q,3) in e.st and e.st[(Q,3)]!=pat[Q]]
        print('     fan at %s excluded by: %s'%(v,bad))
    try: e.pent(S,3); print('  NO contradiction ?!')
    except Contra as x: print('  ',x)
    print('== plain forcing to a fixpoint ==')
    print('list 1, order 123456:',fixpoint(N1,L1,[1,2,3,4,5,6]))
    print('list 1, order 654321:',fixpoint(N1,L1,[6,5,4,3,2,1]))
    print('list 2, order 123456:',fixpoint(N2,L2,[1,2,3,4,5,6]))
    # other orders: string gives the members in order of time, e.g. 213456 = member 2 first
    for o in ['123465','213456','123546','132456','124356']:
        order=[0]*6
        for pos,ch in enumerate(o): order[int(ch)-1]=pos+1
        print('list 1, members in time order %s:'%o,fixpoint(N1,L1,order))
    for drop in range(6):
        mem=[m for i,m in enumerate(L1) if i!=drop]; order=[t for i,t in enumerate(range(1,7)) if i!=drop]
        print('list 1 without member %d:'%(drop+1),fixpoint(N1,mem,order))
