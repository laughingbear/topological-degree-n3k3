import sys,time,pickle
from enc import *
mode=sys.argv[1]; which=sys.argv[2] if len(sys.argv)>2 else 'PQ'
wins={'9':list(WIN.values()),'8':list(WIN.values())[1:],'0':None,'d1':[WIN[k] for k in WIN if k[0]=='L' and k[1]!='L'],'7':list(WIN.values())[1:8]}[mode]
t0=time.time(); E=Enc(wins); g=E.G(); f=E.F(); print('classes',E.classes,'G',len(g),'F',len(f),'time',round(time.time()-t0),flush=True)
P=((0,1,2),(0,3,4),(1,5,6)); QQ=((0,1,2),(0,3,4),(5,6,7))
keys=[P,QQ] if which=='PQ' else [P] if which=='P' else list(BY)
S=Solver('cadical153')
for c in g: S.add_clause(c)
for c in f: S.add_clause(c)
rules={}; C=set(); it=0
print('without circle rules:',S.solve(),round(time.time()-t0),flush=True)
def inst(key,rule):
    for m in BY[key]:
        for s in (1,-1):
            c=set(-s*v*E.L(*[m[i] for i in q]) for q,v in rule)
            if not any(-x in c for x in c): yield tuple(sorted(c))
while True:
    if not S.solve(): print('UNSAT after',it,'rounds; rules',len(rules),'C clauses',len(C),round(time.time()-t0)); res='UNSAT'; break
    it+=1
    M=S.get_model(); val=lambda l: 1 if (M[abs(l)-1]>0)==(l>0) else -1
    new=0; bad=0
    for key,l in TR:
        if key not in keys: continue
        m=l[0]; R=r5(key)
        # skip if an already known rule fires (added this round)
        sg={q:val(E.L(*[m[i] for i in q])) for q in R.quads}
        co=R.core(sg)
        if co is None: continue
        bad+=1
        if (key,co) in rules: continue
        # is it already covered by a rule clause violated in this model
        cl=tuple(sorted(set(-v*E.L(*[m[i] for i in q]) for q,v in co)))
        if cl in C: continue
        rules[key,co]=1; new+=1
        for c in inst(key,co):
            if c not in C: C.add(c); S.add_clause(c)
        if new>=40: break
    print('round',it,'bad triples',bad,'new rules',new,'C',len(C),round(time.time()-t0),flush=True)
    if bad==0: res='SAT'; print('SAT: a sign choice survives all rules'); break
pickle.dump((mode,which,res,list(rules),g,f,C),open(f'cegar-{mode}-{which}.pkl','wb'))
