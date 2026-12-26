# B392: own statement and exact checker of the two rules, and a z3 encoding.
# Quadruple q = (i<j<k<l) in the cyclic order. state(q, x) = True  <=> lower diagonal is i-k (positions 0,2),
#                                                    False <=> lower diagonal is j-l (positions 1,3).
# R4: state(q, .) changes at most once: state(q,x) = dir_q for x < tau_q and (not dir_q) for x > tau_q (tau_q may be absent).
# R5: at every time x that is no change time of the five quadruples of a five-set F there is a corner v of F such that
#     each of the four quadruples of F that contain v has its lower diagonal at v.
# Member (a,b,c) at time x: for every other corner p the quadruple {a,b,c,p} has the lower diagonal that does NOT end at p.
import json, sys
from fractions import Fraction as F
from itertools import combinations
def want_at(q, v):      # value of state(q) that puts the diagonal at corner v of q
    return q.index(v) in (0,2)
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def quads_from_heights(m,z,s,d):
    """exact change time and direction of every quadruple, from real heights s + x d. returns {q:(tau or None, dir)}"""
    Q={}
    for q in combinations(range(m),4):
        a,b,c,p=q
        den=orient(z[a],z[b],z[c])
        la=orient(z[p],z[b],z[c])/den; lb=orient(z[a],z[p],z[c])/den; lc=orient(z[a],z[b],z[p])/den
        A=s[p]-(la*s[a]+lb*s[b]+lc*s[c]); B=d[p]-(la*d[a]+lb*d[b]+lc*d[c])
        # triangle (i,j,k) is a lower face of the four  <=>  l above its plane  <=>  A + xB > 0  <=> state True
        if B==0: Q[q]=(None, A>0)
        else: Q[q]=(-A/B, B<0)
    return Q
def state(Q,q,x):
    tau,dr=Q[q]
    if tau is None or x<tau: return dr
    assert x!=tau
    return not dr
def r5_ok_at(Q,Fset,x):
    qs=[q for q in combinations(Fset,4)]
    for v in Fset:
        if all(state(Q,q,x)==want_at(q,v) for q in qs if v in q): return True
    return False
def check_rules(m,Q,fam,times,window=None):
    """exact check. window=None: all generic times of the line; window=(lo,hi): generic times in the open window only.
    returns (members_ok, number of five-sets violating R5, number of (five-set, interval) tests)"""
    mem_ok=True
    for (a,b,c),x in zip(fam,times):
        for p in range(m):
            if p in (a,b,c): continue
            q=tuple(sorted((a,b,c,p)))
            if Q[q][0] is not None and Q[q][0]==x: mem_ok=False; continue
            # diagonal must not end at p
            if state(Q,q,x)==want_at(q,p): mem_ok=False
    bad=0; tests=0
    for Fs in combinations(range(m),5):
        taus=sorted(set(Q[q][0] for q in combinations(Fs,4) if Q[q][0] is not None))
        if window:
            lo,hi=window
            pts=[lo]+[t for t in taus if lo<t<hi]+[hi]
            xs=[(pts[i]+pts[i+1])/2 for i in range(len(pts)-1)]
        else:
            if not taus: xs=[F(0)]
            else: xs=[taus[0]-1]+[(taus[i]+taus[i+1])/2 for i in range(len(taus)-1)]+[taus[-1]+1]
        ok=True
        for x in xs:
            tests+=1
            if not r5_ok_at(Q,Fs,x): ok=False
        bad+= (not ok)
    return mem_ok,bad,tests
def solve(m,fam,timeout_s=200,order=None,logic=None):
    """z3: is there (theta_k in (0,1), tau_q real, dir_q) with all members valid and R5 at all generic times of the window (0,1)?
    Limits (left: x>tau, right: x>=tau) make every tested state vector the state vector of a generic time of the window."""
    import z3
    quads=list(combinations(range(m),4))
    tau={q:z3.Real('t_'+'_'.join(map(str,q))) for q in quads}
    dr={q:z3.Bool('d_'+'_'.join(map(str,q))) for q in quads}
    th=[z3.Real('th_%d'%k) for k in range(len(fam))]
    S=z3.SolverFor(logic) if logic else z3.Solver()
    S.set('timeout',int(timeout_s*1000))
    for t in th: S.add(t>0,t<1)
    if order is not None:
        for a,b in zip(order,order[1:]): S.add(th[a]<th[b])
    def st_left(q,x):  return z3.Xor(dr[q], x>tau[q])     # state just before x
    def st_right(q,x): return z3.Xor(dr[q], x>=tau[q])    # state just after x
    for k,(a,b,c) in enumerate(fam):
        for p in range(m):
            if p in (a,b,c): continue
            q=tuple(sorted((a,b,c,p)))
            w=want_at(q,p)
            S.add(st_left(q,th[k])==(not w)); S.add(th[k]!=tau[q])
    zero=z3.RealVal(0)
    for Fs in combinations(range(m),5):
        qs=list(combinations(Fs,4))
        def rule(stf,x):
            return z3.Or([z3.And([stf(q,x)==want_at(q,v) for q in qs if v in q]) for v in Fs])
        S.add(rule(st_right,zero))
        for q in qs:
            S.add(z3.Implies(z3.And(tau[q]>0,tau[q]<=1), rule(st_left,tau[q])))
            S.add(z3.Implies(z3.And(tau[q]>=0,tau[q]<1), rule(st_right,tau[q])))
    r=S.check()
    if r==z3.sat:
        M=S.model()
        def val(v):
            x=M.eval(v,model_completion=True); return F(x.numerator_as_long(),x.denominator_as_long())
        Q={q:(val(tau[q]), bool(M.eval(dr[q],model_completion=True))) for q in quads}
        times=[val(t) for t in th]
        return 'sat',Q,times
    return str(r),None,None
