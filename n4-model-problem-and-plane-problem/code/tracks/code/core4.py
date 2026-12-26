import sys,time,random,pickle; t0=time.time(); LIM=float(sys.argv[1])
sys.argv=['check3.py','../out/cert10.json','4','3','none']
exec(open('check3.py').read().split("if __name__=='__main__':")[0])
G=sorted(set(map(tuple,CNF[:ngp]))); M=[tuple(c) for c in CNF[ngp:]]
rnd=random.Random(2)
def core(al,name='glucose4'):
    n=len(VAR); S=Solver(name=name); al=al[:]; rnd.shuffle(al)
    for i,c in enumerate(al): S.add_clause(list(c)+[-(n+1+i)])
    if S.solve(assumptions=range(n+1,n+1+len(al))): return None
    k=[al[l-n-1] for l in S.get_core()]; S.delete(); return k
best=None; run=0
while time.time()-t0<LIM*.6:
    k=core(G+M,rnd.choice(['glucose4','minisat22','glucose3'])); 
    for _ in range(40):
        z=core(k); k=z if len(z)<=len(k) else k
    run+=1
    if best is None or len(k)<len(best): best=k; print('start',run,'core',len(k),'time %.0f'%(time.time()-t0),flush=True)
# single deletions
k=best[:]; rnd.shuffle(k); i=0
while i<len(k) and time.time()-t0<LIM:
    z=core(k[:i]+k[i+1:])
    if z is None: i+=1
    else:
        zs=set(z); k=[c for c in k[:i] if c in zs]+[c for c in k[i+1:] if c in zs]; i=sum(c in zs for c in k[:i])
print('after single deletions',len(k),'complete' if i>=len(k) else 'stopped by time','time %.0f'%(time.time()-t0))
Ms=set(M); m=[c for c in k if c in Ms]; g=[c for c in k if c not in Ms]
pickle.dump((VAR,g,m,{c:LAB[c] for c in m},{c:LABG[c] for c in g}),open('../out/core10.pkl','wb'))
used={abs(l) for c in k for l in c}
print('sign clauses',len(g),'3-term identities',len({LABG[c] for c in g}),'member clauses',len(m),'pair',sum(len(LAB[c][2])==2 for c in m),'circle',sum(len(LAB[c][2])==3 for c in m),'6-ray sets',len({LAB[c][0] for c in m}),'variables',len(used))
