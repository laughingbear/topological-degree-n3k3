"""Exact examples (search proposes; check_examples.py verifies on its own).
E1..: 4-space, order AOeaB. all ten pairs crossing-free (then O,e,a must be a circle);  drop A-O / drop a-B: no circle of O,e,a, the other nine pairs crossing-free.
5-space: common heights of all five triangles; hubs on a line / hubs in a plane."""
import z3, json, random, itertools
from fractions import Fraction as Fr
R=z3.Real; order='AOeaB'; T=dict(zip(order,range(1,6)))
tri={'A':["p'",'q'],'O':["p'","q'"],'e':['p','q'],'a':["p'",'*'],'B':['p',"q'"]}
random.seed(7)
def val(m,v):
    r=m.eval(v,model_completion=True) if not isinstance(v,(int,Fr)) else v
    if isinstance(r,(int,Fr)): return str(Fr(r))
    if not z3.is_rational_value(r): return None
    return str(Fr(r.numerator_as_long(),r.denominator_as_long()))
def four(tag,drop,circlefree,tries=400):
    prs=[pr for pr in itertools.combinations(order,2) if pr not in drop]
    for n in range(tries):
        rn=lambda a,b:Fr(random.randint(4*a,4*b),4)
        # directions and the w-parts of nothing else fixed: solve for third/fourth coordinates and all d with directions fixed
        p0,p1,q0,q1=[Fr(random.randint(1,12),4) for _ in range(4)]
        if p0*q1<=p1*q0: continue
        C={"p'":[1,0,0,0],"q'":[0,1,0,0],'p':[p0,-p1,R('p2'),R('p3')],'q':[-q0,q1,R('q2'),R('q3')],'*':[rn(-3,3),rn(-3,3),R('w2'),R('w3')]}
        f=lambda x:x if not isinstance(x,Fr) else z3.Q(x.numerator,x.denominator)
        C={k:[f(x) for x in c] for k,c in C.items()}
        s=z3.Solver(); s.set('timeout',8000); D={}
        for i,j in prs:
            v=[R(f'd{i}{j}{m}') for m in range(4)]; D[i+j]=v
            g=lambda c:v[0]*c[0]+v[1]*c[1]+v[2]*c[2]+v[3]*c[3]
            s.add(v[2]+v[3]*T[i]<0,v[2]+v[3]*T[j]>0)
            for c in set(tri[i])|set(tri[j]): s.add(g(C[c])==0 if c in tri[i] and c in tri[j] else (g(C[c])<0 if c in tri[i] else g(C[c])>0))
        if circlefree: s.add(*[D['Oa'][m]==D['Oe'][m]+D['ea'][m] for m in range(4)])
        r=s.check()
        if r==z3.sat:
            m=s.model(); o={'kind':'pairs','tag':tag,'dim':4,'order':order,'hubs':{h:['0','0','1',str(T[h])] for h in order},'tri':tri,'dropped':[list(d) for d in drop],'circlefree':circlefree,
             'corners':{k:[val(m,x) for x in c] for k,c in C.items()},'d':{k:[val(m,x) for x in v] for k,v in D.items()}}
            if None in sum(o['corners'].values(),[])+sum(o['d'].values(),[]): continue
            print(tag,'found after',n+1,flush=True); return o
    print(tag,'NOT found'); return None
def five(tag,plane,tries=2000):
    # y_i in R^5 fixed at random, corners by LP: y_i.c = h_c on own corners, < h_c elsewhere; slopes keep the order p,p',q',q of the first two coordinates (u2=-1)
    sl={'p':-3,"p'":-1,"q'":1,'q':3,'*':0}
    for n in range(tries):
        k=2 if plane else 3
        Y={h:[random.randint(-6,6) for _ in range(k)]+([random.randint(-6,6) for _ in range(3)] if plane else [-T[h]**2,2*T[h]]) for h in order}
        s=z3.Solver(); hub={}; C={}; H={}
        for h in order:
            hub[h]=[0]*k+[1,T[h]]+([R('s'+h)] if plane else []); H[h]=R('g'+h)
        for c in sl: C[c]=[sl[c],-1]+([] if plane else [R('x'+c)])+[R('m'+c+str(j)) for j in range(3 if plane else 2)]; H[c]=R('g'+c)
        pts={**hub,**C}
        for h in order:
            for nme,pt in pts.items():
                v=sum(a*b for a,b in zip(Y[h],pt)); own=nme==h or nme in tri[h]
                s.add(v==H[nme] if own else v<=H[nme]-1)
        if s.check()==z3.sat:
            m=s.model(); print(tag,'found after',n+1,flush=True)
            return {'kind':'heights','tag':tag,'dim':5,'order':order,'tri':tri,'hubs':{h:[val(m,x) for x in v] for h,v in hub.items()},'corners':{c:[val(m,x) for x in v] for c,v in C.items()},
              'heights':{c:val(m,x) for c,x in H.items()},'y':{h:[str(x) for x in Y[h]] for h in order}}
    print(tag,'NOT found'); return None
if __name__=='__main__':
    ex=[four('4-space, all ten pairs crossing-free',[],False),
        four('4-space, pair A-O dropped, no circle',[('A','O')],True),
        four('4-space, pair a-B dropped, no circle',[('a','B')],True),
        five('5-space, hubs on a line',False), five('5-space, hubs in a plane',True)]
    json.dump([e for e in ex if e],open('examples.json','w'),indent=1)
