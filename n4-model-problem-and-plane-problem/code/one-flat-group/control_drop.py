"""Control for part D of check_proof.py: the same raw system with one ingredient removed must be satisfiable (not vacuous)."""
import z3, io, contextlib
src=open('check_proof.py').read().split('import sys\n')[0]
a=src
for x,y in (("def whole(name,order):","def whole(name,order,keep=(0,1),summ=True):"),("+[v13[m]==v12[m]+v23[m] for m in range(4)]","+([v13[m]==v12[m]+v23[m] for m in range(4)] if summ else [])"),("for n,(i,j) in enumerate(prs):","for n,(i,j) in [(n,pr) for n,pr in enumerate(prs) if n in keep]:"),("open('whole_'","open('/tmp/ctl_'")):
    assert x in src; src=src.replace(x,y)
with contextlib.redirect_stdout(io.StringIO()): exec(src)
for n,o in (('V','AOeaB'),('W','BaeOA'),("V'",'AaeOB'),("W'",'BOeaA')):
    for k,s in (((0,),True),((1,),True),((0,1),False)): print('keep pairs',k,'sum condition',s,end=': '); whole(n,o,k,s)
