from h4 import *
import re
s=open('../h4-work/ip_runs.txt').read().split('V 41')[1];tot=None;hs=[]
for k,ch in re.findall(r'hull (\d+) chains \(([^)]*)\) x 1',s):
    k=int(k);X=planar(k,list(map(int,ch.split(','))));assert len(X)==39 and hull(X)==k;hs.append(k);e=Ej(X);tot=[a+b for a,b in zip(tot,e)] if tot else e
print(41,hs,[x*41 for x in tot]==cyc(41))
