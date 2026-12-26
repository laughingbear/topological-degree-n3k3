# linear program for multipliers and shares against complete clean stars of small degree
import sys,time,pickle,collections,itertools,os
import numpy as np, highspy
from concurrent.futures import ProcessPoolExecutor
import price,stars
LM=8
ROLES=['vB','vT','BB','BT','TT','vO','BO','TO']
W=['m','u','a1','a2','M','Xb','h','b2','bs','bi']
def norm(cat): 
    return cat if cat in ROLES else cat[::-1]
def neg(cat): return ('neg',norm(cat) if cat!='TT' else 'TT')
NEGR={'TT':6,'TO':8}
def pi(L): return 1.5*24/(L*(L+1)*(L+2)*(L+3)*(L+4))
class LP:
    def __init__(s,lmax=LM,box=None):
        h=s.h=highspy.Highs(); h.setOptionValue('output_flag',False); s.ix={}
        inf=highspy.kHighsInf
        def var(n,lo=-inf,hi=inf): s.ix[n]=h.getNumCol(); h.addVar(lo,hi)
        s.var=var
        for n in ['eps','c0','al','be','de']+W: var(n,-10,10)
        for L in range(1,LM+1):
            for r in ROLES: var((L,r),0,pi(L) if L<=lmax and price.counts(L)[r]>0 else 0)
        for r in NEGR: var(('neg',r),0,2.5)
        s.row({'m':3,'al':-1,'de':1,'c0':.5},0); s.row({'u':2,'a1':2,'al':-1},0); s.row({'bs':1,'a2':3,'al':-1,'de':-1},0)
        s.row({'bi':4,'al':-1,'de':-2},0); s.row({'Xb':1,'M':3,'al':-1,'be':-3,'de':-1},0); s.row({'h':1,'b2':3,'al':-1,'be':-3,'de':-2},0)
        s.row({'al':1,'be':1,'c0':-.5,'eps':1},0); s.row({'al':-1,'be':-1,'c0':.5,'eps':-1},0)
        for L in range(1,LM+1):
            c=price.counts(L); s.row({(L,r):c[r] for r in ROLES if c[r]},pi(L))
            for r in ROLES:
                if L<LM: s.row({(L+1,r):1,(L,r):-1} if price.counts(L)[r] else {(L+1,r):0},0)
        s.row({('neg','TT'):6,('neg','TO'):8,'be':4},2.5)
        h.changeColCost(s.ix['eps'],1); h.changeObjectiveSense(highspy.ObjSense.kMaximize)
    def row(s,d,ub=None,lb=None):
        inf=highspy.kHighsInf; idx=np.array([s.ix[k] for k in d],dtype=np.int32); v=np.array(list(d.values()),dtype=float)
        s.h.addRow(-inf if lb is None else lb,inf if ub is None else ub,len(idx),idx,v)
    def solve(s):
        s.h.run(); x=s.h.getSolution().col_value; return {n:x[i] for n,i in s.ix.items()}
def star_row(ft,br):
    d={'c0':-1.0}
    for n,x in zip(W,ft):
        if x: d[n]=d.get(n,0)+x
    for b in br:
        key=('neg',norm(b[2])) if b[0]=='neg' else (b[0],norm(b[1]))
        d[key]=d.get(key,0)+1
    return d
def job(a):
    k,st,SH,NEG,cap=a
    X=price.Star(k,st); X.prices(SH,NEG,{}); c=X.solve(60,cap=cap)
    if isinstance(c,tuple): return c[1],None
    if c is None: return None,None
    return c,X.broken_full()
def tables(x):
    SH=price.table({(L,r):x[(L,r)] for L in range(1,LM+1) for r in ROLES}); NEG={'TT':x[('neg','TT')],'TO':x[('neg','TO')],'OT':x[('neg','TO')]}
    return SH,NEG
def run(ks,lmax=LM,maxit=60,tol=1e-6,rows=None,keep=None,batch=24,tmax=3000,sub=None):
    P=LP(lmax); S=[]
    for k in ks:
        A=[st for st in stars.allstars(k) if price.ball(st,k) is not None] if sub is None else sub[k]
        S+=[(k,st,stars.features(st)) for st in A]
        print('degree',k,'stars',len(A),flush=True)
    rows=rows if rows is not None else {}
    dead=set(); t0=time.time()
    for r in rows.values(): P.row(r,lb=0)
    prof=collections.defaultdict(list)
    with ProcessPoolExecutor(2) as ex:
        for it in range(maxit):
            x=P.solve(); SH,NEG=tables(x)
            base=[(sum(x[n]*f for n,f in zip(W,ft))-x['c0'],i) for i,(k,st,ft) in enumerate(S) if i not in dead]
            base=sorted(b for b in base if b[0]<-tol)
            # known profiles first
            def known(i):
                v=[sum(x[a]*c for a,c in r.items()) for r in prof[i]]
                return min(v) if v else None
            print('it',it,'eps %.6g'%x['eps'],'gain eta %.3g'%(x['eps']/12),'neg base',len(base),'c0 %.4g'%x['c0'],'%.0fs'%(time.time()-t0),flush=True)
            added=0; pos=0; tested=0
            while pos<len(base) and added<batch:
                B=base[pos:pos+16]; pos+=16
                for (b,i),(c,br) in zip(B,ex.map(job,[(S[i][0],S[i][1],SH,NEG,-b) for b,i in B])):
                    tested+=1
                    if c is None: dead.add(i); continue
                    if br is None: continue
                    if b+c<-tol:
                        r=star_row(S[i][2],br); prof[i].append(r); key=(i,tuple(sorted(map(str,r.items()))))
                        if key not in rows: rows[key]=r; P.row(r,lb=0); added+=1
            print('   tested',tested,'added',added,flush=True)
            if not added: break
            if time.time()-t0>tmax: print('TIME'); break
    return x,rows,S
if __name__=='__main__':
    ks=list(map(int,sys.argv[1].split(','))); lm=int(sys.argv[2]) if len(sys.argv)>2 else LM
    x,rows,S=run(ks,lm,tmax=float(sys.argv[3]) if len(sys.argv)>3 else 3000)
    pickle.dump((x,rows),open('lp_%s_%d.pkl'%(sys.argv[1].replace(',','_'),lm),'wb'))
    for n,v in x.items():
        if abs(v)>1e-9: print(n,'%.6g'%v)
