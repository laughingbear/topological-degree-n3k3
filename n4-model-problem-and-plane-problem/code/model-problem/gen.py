import sys;from fractions import Fraction as F
r=F(sys.argv[1]);n=int(sys.argv[2]);s=F(sys.argv[3]);y=[];t=''
for j in range(n):
  y+=[str(r**j),str(s*r**j)];t+='UR'
print(len(y)-1,'0,1/4,1/2,3/4,1',1000,','.join(y[:-1]),t[:-1],1e8)
