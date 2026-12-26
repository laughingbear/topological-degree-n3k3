from fractions import Fraction as Fr
from z3 import *
import circ, circ2
def val(m,x):
    if not is_expr(x): x=RealVal(x)
    v=m.eval(x,model_completion=True); v=v if is_rational_value(v) else v.approx(30)
    return Fr(v.numerator_as_long(),v.denominator_as_long())
def signs_ok(d,h1,h2,mem,C,T):
    f=lambda c:sum(a*b for a,b in zip(d,c)); hub=lambda h:(0,0,1,T[h])
    if not(f(hub(h1))<0<f(hub(h2))): return False
    for c in mem[h1]:
        if not (f(C[c])==0 if c in mem[h2] else f(C[c])<0): return False
    return all(f(C[c])>0 for c in mem[h2] if c not in mem[h1])
for n in circ.L:
    o,mem,ci=circ.L[n]
    # (1) positive control: all TEN pairs do not cross, all triples except the named one circle free
    s,C,T,D=circ.build(o,mem,circ.allpairs(o),ci,forbid=False); s+=[T['e']==0,Real('c')>0,Real('c')<1]
    r=circ2.run(s,60,'nra'); m=r[2]
    CC={k:[val(m,x) for x in v] for k,v in C.items()}; TT={k:val(m,x) for k,x in T.items()}
    ok=all(signs_ok([val(m,x) for x in D[p]],*p,mem,CC,TT) for p in D) and all(TT[a]<TT[b] for a,b in zip(o,o[1:]))
    # with these fixed corners: is each triple free of a circle? (now linear, decided exactly)
    free=[]
    from itertools import combinations
    for tr in combinations(o,3):
        d=[Real(f'u{k}') for k in range(4)]; e=[Real(f'w{k}') for k in range(4)]
        ev=lambda d,c:Sum([d[k]*RealVal(str(c[k])) for k in range(4)]); S=Solver()
        def sep(d,a,b):
            h=lambda t:[0,0,1,TT[t]]
            S.add(ev(d,h(a))<0,ev(d,h(b))>0)
            for c in mem[a]: S.add(ev(d,CC[c])==0 if c in mem[b] else ev(d,CC[c])<0)
            for c in mem[b]:
                if c not in mem[a]: S.add(ev(d,CC[c])>0)
        a,b,c=tr; sep(d,a,b); sep(e,b,c); sep([d[k]+e[k] for k in range(4)],a,c)
        free.append((''.join(tr),str(S.check())))
    print(n,'all 10 pairs, recheck with fractions:',ok,'| circles:',[x for x,y in free if y=='unsat'],'named',''.join(ci))
    # (2) drop one hypothesis at a time
    f=(o[0],o[1]); g=(o[3],o[4]); out=[]
    out.append(('without '+''.join(f),circ2.run(circ2.cons(n,[p for p in circ.allpairs(o) if p!=f]),60,'nra')[0]))
    out.append(('without '+''.join(g),circ2.run(circ2.cons(n,[p for p in circ.allpairs(o) if p!=g]),60,'nra')[0]))
    # order of directions dropped: p' and q' free against p,q -> replace p=(1,-1),q=(-c,1) by p=(1,1) (p between p' and q')
    old=circ.corner
    circ.corner=lambda k,norm:[RealVal(1),RealVal(1),Real('p3'),Real('p4')] if k=='p' else old(k,norm)
    s2,C2,_,_=circ.build(o,mem,[f,g],ci); s2=[x for x in s2 if not (C2['p'][0] is None)]
    circ.corner=old
    # remove the six determinant conditions (they stand directly after the 4 order conditions)
    s2=s2[:4]+s2[10:]+[Real('c')>0,Real('c')<1]
    out.append(('p between p\' and q\' instead',circ2.run(s2,60,'nra')[0]))
    print('    ',out)
