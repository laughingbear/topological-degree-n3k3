# A2's own code (tree.py rows, fixp, check) on the 134 patterns of final2 with its weights; everything written into my folder
import sys,os
H='/home/claude/gap1/B222/a2f2/'; os.chdir('/home/claude/gap1/A2/v5'); sys.path.insert(0,'.'); sys.argv=['x']
from lp import *
from conv137 import read,make
U=10; C=dict(u=32,a1=0,a2=25,M=19,Xb=-21,h=2,b2=16,bs=3,bi=23,one=-100,mark=0)
P=productions(); F=Fast(P); F.C=C; z=Pats()
for c in read('/home/claude/gap1/B222/w220/p2.pat'): N_,A_,O_=make(c); addall(z,N_,A_)
F.write(z,H+'table.txt')
for nm,o in (('open','200'),):
    r=subprocess.run(['./fixp',H+'table.txt','400','0',str(-10**9),H+nm+'.txt',o,'1'],capture_output=True,text=True).stdout.strip().split('\n'); print(nm,r[-2],r[-1],flush=True)
    print(subprocess.run(['./check',H+'table.txt',H+nm+'.txt',o],capture_output=True,text=True).stdout.strip(),flush=True)
