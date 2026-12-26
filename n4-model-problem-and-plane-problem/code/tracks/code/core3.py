import sys,time,random,pickle; t0=time.time(); LIM=float(sys.argv[1])
sys.argv=['check3.py','../out/cert10.json','4','3','none']
exec(open('check3.py').read().split("if __name__=='__main__':")[0])
G=sorted(set(map(tuple,CNF[:ngp]))); M=[tuple(c) for c in CNF[ngp:]]; assert all(c in LAB for c in M)
print('start',len(G),len(M),flush=True)
def core(G,M,seed,name='glucose4'):
    # first the member clauses get switches only (sign rules hard), then all
    n=len(VAR); S=Solver(name=name); al=[(0,c) for c in G]+[(1,c) for c in M]; random.Random(seed).shuffle(al)
    for i,(t,c) in enumerate(al): S.add_clause(list(c)+[-(n+1+i)])
    if S.solve(assumptions=range(n+1,n+1+len(al))): return None
    k=[al[l-n-1] for l in S.get_core()]; S.delete()
    return [c for t,c in k if t==0],[c for t,c in k if t==1]
best=(G,M); i=0; same=0
while time.time()-t0<LIM and same<8:
    r=core(*best,i); i+=1; assert r
    same=same+1 if len(r[0])+len(r[1])>.995*(len(best[0])+len(best[1])) else 0
    best=r; print('sign clauses',len(r[0]),'member clauses',len(r[1]),'time %.0f'%(time.time()-t0),flush=True)
# drop member clauses in blocks, sign clauses of the present core plus nothing
def unsat(G,M):
    S=Solver(name='cadical153',bootstrap_with=list(G)+list(M)); r=S.solve(); S.delete(); return not r
Mx=list(best[1]); b=max(1,len(Mx)//8)
while time.time()-t0<LIM and b:
    j=0
    while j<len(Mx) and time.time()-t0<LIM:
        t=Mx[:j]+Mx[j+b:]
        if unsat(best[0],t): Mx=t
        else: j+=b
    print('member clauses',len(Mx),'block',b,'time %.0f'%(time.time()-t0),flush=True); b//=2
pickle.dump((VAR,best[0],Mx,{c:LAB[c] for c in Mx}),open('../out/core10.pkl','wb'))
used={abs(l) for c in best[0]+Mx for l in c}
print('variables used',len(used),'pair rules',sum(len(LAB[c][2])==2 for c in Mx),'circle rules',sum(len(LAB[c][2])==3 for c in Mx),'6-ray sets',len({LAB[c][0] for c in Mx}),'clause lengths',sorted(map(len,Mx))[-1])
print('members used',sorted({m for c in Mx for m in LAB[c][2]}),'axes in used variables',{e:sum(e in S for S,v in VAR.items() if v in used) for e in('e1','e2','e3','e4')})
