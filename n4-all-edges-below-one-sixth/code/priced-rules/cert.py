# B220: proof files. For each pattern: final clause list + learned facts -> cadical proof -> drat-trim; each learned fact that the proof uses is proved in the same way.
import sys,subprocess,os,time,tempfile
import sat
CAD='/home/claude/gap1/main/cadical/build/cadical'; DT='/home/claude/gap1/main/drat-trim/drat-trim'
if not os.path.exists(CAD): CAD=os.path.expanduser('~/gap1/cadical/build/cadical'); DT=os.path.expanduser('~/gap1/drat-trim/drat-trim')
def prove(cl,nv,d,core=False):
    f=d+'/a.cnf'; pr=d+'/a.drat'
    with open(f,'w') as o:
        o.write('p cnf %d %d\n'%(nv,len(cl))); o.write('\n'.join(' '.join(map(str,c))+' 0' for c in cl)+'\n')
    r=subprocess.run([CAD,'-q','--no-binary',f,pr],capture_output=True,text=True)
    if r.returncode!=20: return False,None
    a=[DT,f,pr,'-t','2000']+(['-c',d+'/core'] if core else [])
    r=subprocess.run(a,capture_output=True,text=True)
    ok='s VERIFIED' in r.stdout
    used=None
    if core and ok: used={tuple(sorted(map(int,l.split()[:-1]))) for l in open(d+'/core') if l.strip() and l[0]!='p'}
    return ok,used
def main():
    PS=sat.read(sys.argv[1]); sel=eval(sys.argv[2],{'PS':PS,'len':len,'range':range}); d=tempfile.mkdtemp()
    for i in sel:
        t=time.time()
        for full,par,r,M in sat.decide(PS[i],600): pass
        if r!='IMPOSSIBLE': print(PS[i].idx,r,'NO PROOF',flush=True); continue
        lc=[tuple(sorted([-x for x in core]+[M.L.N(T,sg)])) for T,sg,core in M.learned]
        nv=M.L.V.n
        ok,used=prove(M.C+[list(c) for c in lc],nv,d,True)
        need=[k for k,c in enumerate(lc) if used and c in used]; bad=0
        # the clause lists of sat.py for the second model hold only true statements about r
        for k in need:
            T,sg,core=M.learned[k]; tgt=sg*M.L.chi(*T,M.nr)
            o,_=prove(M.rclauses+[[x] for x in core]+[[tgt]],M.L.V.n,d); bad+=not o
        print(PS[i].idx,'part' if full else 'objects','parity' if par else 'nopar','final','VERIFIED' if ok else 'FAILED','facts used',len(need),'of',len(lc),'not verified',bad,'%.0fs'%(time.time()-t),flush=True)
main()
