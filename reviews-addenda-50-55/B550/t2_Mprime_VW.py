# M' : from Rule R conditions only; and V,W with free corners when the needed hubs on both sides are present (reader's addition)
import z3, itertools, sympy as S
xs=dict(p1=z3.Real('xp1'),p2=z3.Real('xp2'),r=z3.Real('xr'),q1=z3.Real('xq1'),q2=z3.Real('xq2'))
A3={k:z3.Real('b_'+k) for k in xs};A4={k:z3.Real('c_'+k) for k in xs}
def Ph(i,j,r,T):
    f=lambda c:T*A3[c]-A4[c]
    return (xs[j]-xs[r])*f(i)+(xs[r]-xs[i])*f(j)-(xs[j]-xs[i])*f(r)
def pos(i,j,t,h): return z3.Or(Ph(i,j,'r',t)>0,Ph(i,j,'r',h)>0)
def neg(i,j,t,h): return z3.Or(Ph(i,j,'r',t)<0,Ph(i,j,'r',h)<0)
t11,t12,t22,t21,h,h1,k1,k2,k3,k4=z3.Reals('t11 t12 t22 t21 h h1 k1 k2 k3 k4')
# (xi_rq1 - xi_rq2) * positive : xi_rq=(a_q-a_r)/(x_q-x_r)
def G(T):
    f=lambda c:T*A3[c]-A4[c]
    return (f('q1')-f('r'))*(xs['q2']-xs['r'])-(f('q2')-f('r'))*(xs['q1']-xs['r'])
order=[xs[p]<xs['r'] for p in('p1','p2')]+[xs[q]>xs['r'] for q in('q1','q2')]
base=order+[t11<h,h<t12,t22<h1,h1<t21,pos('p1','q1',t11,h),neg('p1','q2',h,t12),pos('p2','q2',t22,h1),neg('p2','q1',h1,t21)]
ex=[z3.And(k1<t11,neg('p1','q1',k1,t11)),z3.And(k2>t12,pos('p1','q2',t12,k2)),z3.And(k3<t22,neg('p2','q2',k3,t22)),z3.And(k4>t21,pos('p2','q1',t21,k4))]
def chk(cs,name):
    s=z3.Solver(); s.set('timeout',60000); s.add(cs); print(name,s.check(),flush=True)
chk(base+ex+[z3.Not(z3.And(G(h)>0,G(h1)<0))],"M' all four extra hubs, negation of 'zero strictly between h and h''")
chk(base+ex,"M' hypotheses consistent")
for sub in itertools.product([0,1],repeat=4):
    if sum(sub)==3 or sub in((0,1,0,1),(1,0,1,0)): chk(base+[x for x,b in zip(ex,sub) if b]+[z3.Not(G(h)*G(h1)<0)],"M' with extra hubs %s only, negation"%(sub,))
