import sys,time
from homog import *
r=int(sys.argv[1]);xs=range(int(sys.argv[2]));ys=range(int(sys.argv[3]));hom=sys.argv[4]!='0'
t=time.time();pts,mem=grid(r,xs,ys);H=Homog(pts,r,xs,ys,5,hom)
for T in mem:H.face(T)
print('pts',len(pts),'members',len(mem),'facecl',len(H.clauses),flush=True)
H.GP();print('vars',len(H.names)-1,'gp',H.ngp,'clauses',len(H.clauses),'gen %.0fs'%(time.time()-t),flush=True)
H.dimacs('/tmp/r5.cnf');res,val,dt=solve('/tmp/r5.cnf',len(H.names)-1,float(sys.argv[5]));print(res,'%.1fs'%dt)
