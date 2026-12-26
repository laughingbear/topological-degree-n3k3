import pat,opt,sys,itertools,numpy as np
import importlib
n=int(sys.argv[1]);keep=sys.argv[2];tries=int(sys.argv[3]);steps=int(sys.argv[4])
f=lambda r,s:'*' if r==s else (r,s)
lm=pat.patt(n,f)
inv={v:k for k,v in lm[0].items()}
def desc(t):
    m=lm[1][t];return inv[m[1]][1],inv[m[2]][1]
ot=opt.triples
def ty(t):
    c=[desc(x) for x in t];d=[x for x in c if x[0]==x[1]];o=[x for x in c if x[0]!=x[1]]
    if len(d)==2:
        k=len({d[0][0],d[1][0]}&set(o[0]));return '2'+str(k)      # 22: T_r,T_s,(r,s) ; 21: one shared; 20 none
    if len(d)==1:
        sh=len({o[0][0]}&{o[1][0]})+len({o[0][1]}&{o[1][1]})
        return '1'+str(sh)
    return str(len(d))+'x'
def tr(mem):
    P,S=ot(mem);T=list(itertools.combinations(range(len(mem)),3))
    k=[i for i,t in enumerate(T) if ty(t) in keep.split(',')]
    return P[k],S[k]
opt.triples=tr
P,S=tr(lm[1]);print('triples',len(P))
def h(X,lab): pass
r=pat.feas(lm,tries,steps,pr=None,verbose=False)
print(n,keep,'FEASIBLE' if r[0] else 'not found','%.3g'%r[2])
