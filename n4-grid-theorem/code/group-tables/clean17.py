# the finite statement of the clean page: 8 windows, rules P1-P4,P6-P8,Q0-Q3 only; writes cnf + proof
s=open('sub17.py').read()
s=s[:s.index("t0=time.time()")].replace("NW=int(sys.argv[1])","NW=8").replace("lib=json.load(open('../grid2/prover-ramsey/library.json'))","lib=json.load(open('../grid2/prover-ramsey/library.json'));lib['path']=[lib['path'][i] for i in(1,2,3,4,6,7,8)];lib['one']=lib['one'][:4]")
s=s.replace("S.add_clause(","ALL.append(").replace("S=Solver(name='glucose4')","ALL=[]")
exec(s)
sv=set(sel.values());cl=set()
for c in ALL:
    c=tuple(sorted(l for l in c if -l not in sv))
    cl.add(c)
cl=sorted(cl);print('variables',N,'clauses',len(cl))
S=Solver(name='cadical153',bootstrap_with=cl);print('cadical','SAT' if S.solve() else 'UNSAT',flush=True);S.delete()
S=Solver(name='glucose4',bootstrap_with=cl,with_proof=True);print('glucose',S.solve());open('clean17.drup','w').write('\n'.join(S.get_proof())+'\n')
open('clean17.cnf','w').write('p cnf %d %d\n'%(N,len(cl))+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
