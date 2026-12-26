import sys,re,time
from my import *
page={}
for l in open('P762.md'):
    m=re.match(r'\| (\d+) \| (\d+) \| (\d+) \| ([\d.]+) \| ([\d.]+) \| (\d+) / (\d+) / (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| ([\d.]+)',l)
    if m: page[int(m[1])]=[float(x) for x in m.groups()]
print('page rows',len(page))
for fn in sys.argv[1:]:
    print(fn)
    for hd,P in load(fn):
        t=time.time(); V=len(P); assert f'SHAPE V {V} ' in hd
        try: r=analyse(P)
        except Bad as e: print(V,'BAD',e); continue
        c=sorted(r['cost']); E=V*(V-1)//2; h=r['hist']; g=greedy(r['tri'],r['d'])
        row=[V,r['beta'],8*V-45,r['beta']/V,r['beta']/E,c[0],c[V//2],c[-1],h.get(3,0),h.get(4,0),h.get(6,0),r['maxdeg'],r['br'],r['T8'],g,g/V/V]
        print(V,'allE',r['allE'],'beta',r['beta'],'share %.4f'%row[4],'cost',c[0],c[(V-1)//2],c[V//2],c[-1],'br',r['br'],'T8',r['T8'],'greedy',g,'hist',h,'(E4+E6/2)/E %.3f'%((h.get(4,0)+h.get(6,0)/2)/E),'%.0fs'%(time.time()-t))
        if 'BEST' in fn and V in page:
            p=page[V]; names='V beta 8V-45 b/V share c1 c2 c3 E3 E4 E6 maxdeg br T8 disj'.split()
            df=[(n,a,b) for n,a,b in zip(names,p,row) if abs(a-b)>(0.0051 if n=='b/V' else 6e-5 if n=='share' else 0)]
            if p[3]!=round(p[1]/V,2) and abs(p[3]-p[1]/V)>.0051: df.append('b/V')
            if abs(p[15]-p[14]/V/V)>.00051: df.append(('d/V2',p[15],p[14]/V/V))
            print('   DIFF',df)
        sys.stdout.flush()
