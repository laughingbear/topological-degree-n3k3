# the three parity patterns with P2' also for the parity clauses: T={p,q,c,c'} with no NAMED corner beyond only if cc' is a side of an own fan triangle
import sys;sys.path.insert(0,'/home/claude/gap1/B220/work')
import sat
old=sat.Model.rules
def rules(self,T,sg):
    out=old(self,T,sg)
    if self.parity and 0 in T and 1 in T and T not in self.free4:
        g=self.nr-1;gv={abs(self.L.s(*[g if y==x else y for y in T])) for x in T};N=self.L.N(T,sg);oth=[v for v in self.named if v not in T]
        b=[sg*self.L.chi(*T,v) for v in oth];new=[]
        for c in out:
            if any(abs(l) in gv for l in c): c=c+b      # only when a named corner is beyond
            new.append(c)
        out=new
    return out
for P in sat.read('/home/claude/gap1/B220/work/final137.pat'):
    if P.mode=='nopar':continue
    for nm,f in(('as in B220',old),("with P2'",rules)):
        sat.Model.rules=f
        for full in(False,True):
            M=sat.Model(P,True,full);r=M.run(250);print(P.idx,nm,'part' if full else 'objects',r,'%.0fs'%M.time,flush=True)
            if r=='IMPOSSIBLE':break
