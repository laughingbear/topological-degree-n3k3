# text DRAT -> binary DRAT
import sys
o=bytearray()
for l in open(sys.argv[1]):
    w=l.split()
    if not w:continue
    t='a'
    if w[0]=='d':t='d';w=w[1:]
    o+=t.encode()
    for z in map(int,w):
        u=0 if z==0 else (2*z if z>0 else -2*z+1)
        while u>127:o.append(u&127|128);u>>=7
        o.append(u)
open(sys.argv[2],'wb').write(o)
