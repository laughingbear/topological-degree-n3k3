# B391: compare my walk-order member lists with the member lists stored in the builder's exact files (READ ONLY input).
import json, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from honey import walk
base='../../step5/cp-twotop-build/'
for fn,A,R in [('hc_2_4.json',2,4),('hc_3_4.json',3,4),('twotop_4_first16.json',4,4),('twotop_5_first19.json',5,4),('twotop_6_first22.json',6,4)]:
    d=json.load(open(base+fn)); path,mem,B,C,s=walk(A,R)
    mine=[[t[0]-1,A+t[1]-1,A+B+t[2]-1] for t in mem]
    n=len(d['members'])
    print(fn,'file has',n,'members; equal to the first',n,'of my',len(mine),'in walk order:',d['members']==mine[:n], '; 3A+4 =',3*A+4)
# longest prefix of the walk-order list without a complete list 1
for R in (4,5,6):
    for A in range(4,9):
        path,mem,B,C,s=walk(A,R); pos={t:i+1 for i,t in enumerate(mem)}
        last=min(max(pos[t] for t in [(a+2,B-1-a,1),(a+3,B-2-a,1),(a,B-1-a,3),(a+2,B-5-a,5),(a+3,B-6-a,5),(a,B-5-a,7)]) for a in range(1,A-2))
        print('A=%d R=%d: first prefix containing a complete list 1 has %d members (3A+5 = %d) of %d'%(A,R,last,3*A+5,len(mem)))
