import re,os
seen=set()
def go(m):
    p=m.replace('.','/')+'.lean'
    if m in seen or not os.path.exists(p): return
    seen.add(m)
    for l in open(p):
        r=re.match(r'\s*(?:public\s+)?import\s+(.*)',l)
        if r:
            for x in r.group(1).split(): go(x)
go('BelowSixth.Final')
L=sorted(seen); print(len(L)); open('../B360/mods.txt','w').write('\n'.join(m.replace('.','/')+'.lean' for m in L)+'\n')
on={'BelowSixth/'+f for f in os.listdir('BelowSixth') if f.endswith('.lean')}|{'LeanShapes/'+f for f in os.listdir('LeanShapes')}
print('not imported',sorted(on-{m.replace('.','/')+'.lean' for m in L}))
# stale check: olean newer than source
for m in L:
    s=m.replace('.','/'); o='.lake/build/lib/lean/'+s+'.olean'
    if not os.path.exists(o): print('no olean',m)
    elif os.path.getmtime(o)<os.path.getmtime(s+'.lean'): print('stale',m)
