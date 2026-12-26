import re,sys,collections
D=collections.defaultdict(lambda:collections.defaultdict(lambda:-99)); n=collections.Counter()
for f in sys.argv[1:]:
  for l in open(f):
    m=re.search(r' V (\d+) beta (\d+).*min (-?\d+) mean ([\d.]+) max (-?\d+) \|(.*)',l)
    if not m: continue
    V=int(m[1]); n[V]+=1; 
    if int(m[5])-int(m[3])<8 and V>14: continue
    w={int(a):int(b) for a,b in re.findall(r' (\d):-?\d+/(-?\d+)',m[6])}; w['min']=int(m[3]); w['mean']=float(m[4]); w['max']=int(m[5]); w['ratio']=round(float(m[4])*V/int(m[2]),2)
    for k,v in w.items(): D[k][V]=max(D[k][V],v)
Vs=[v for v in sorted(n) if v in (12,14,16,18,20,22,24,26,28,30,32,34,36,40)]
print('rule',*Vs,sep='\t'); print('n',*[n[v] for v in Vs],sep='\t')
for k in [0,1,2,3,4,5,7,'min','mean','max','ratio']: print(k,*[D[k][v] for v in Vs],sep='\t')
