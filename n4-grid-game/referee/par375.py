import re, sys, collections
rows={}
for line in open(sys.argv[1]):
    m=re.match(r"c=(\d) shared=\[(.*?)\] tau=\[(.*?)\] :: \{(.*)\}",line.strip())
    if not m: continue
    c=int(m.group(1)); sh=tuple(x for x in m.group(2).split(',') if x)
    tau=m.group(3); pr=tuple(sorted(p.split('=')[0] for p in tau.split(',') if p.endswith('=1')))
    vals=set(float(v.split(':')[0].strip("' ")) for v in m.group(4).split(','))
    assert len(vals)==1, line
    rows[(c,tuple(sorted(sh)),pr)]=vals.pop()
keys=set((c,sh) for c,sh,pr in rows)
print('entries',len(rows),'keys (c,ports on cycle)',len(keys))
bad=[];odd=[];summary=collections.defaultdict(set)
for (c,sh,pr),v in rows.items():
    base=rows[(c,sh,())]
    d=v-base
    summary[(c,len(pr))].add(d)
    if (d-len(pr))%2!=0:
        odd.append((c,sh,pr,d))
print('unpriced by c',sorted(set((c,rows[(c,sh,())]) for c,sh in keys)))
print('change sets by (c,#priced):',dict(sorted((k,sorted(v)) for k,v in summary.items())))
print('odd-parity entries:',odd)
