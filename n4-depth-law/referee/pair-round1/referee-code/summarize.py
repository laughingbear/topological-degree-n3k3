import json, glob, collections
rows=collections.defaultdict(lambda: dict(restarts=0,hits=0,best=collections.Counter(),runs=0))
for fn in sorted(glob.glob('out/search_V*.json'))+sorted(glob.glob('out/seeded_V*.json')):
    R=json.load(open(fn)); kind=('seeded ' if R.get('seeded') else '')+('half-space (points in R^3)' if R['hs'] else 'general map')
    k=(kind,R['V'],R['d']); r=rows[k]; r['restarts']+=R['restarts']; r['hits']+=R['nhits']; r['runs']+=1; r['b']=R['b']
    for a,c in R['best'].items(): r['best'][a]+=c
print("kind | V | dist | b | 2b | restarts | best S reached: count | VERIFIED S=2b")
for k in sorted(rows):
    r=rows[k]; print(f"{k[0]} | {k[1]} | {k[2]} | {r['b']} | {2*r['b']} | {r['restarts']} | {dict(sorted(r['best'].items()))} | {r['hits']}")
print()
print("half-space walks inside {S = target}: V | dist | target S (2b?) | seeds | walks | median t* start | best t* | half-space reached")
for fn in sorted(glob.glob('out/hswalk_*.json')):
    R=json.load(open(fn))
    if 'target_S' not in R: R['target_S']=2*R['b']
    print(f"{R['V']} | {R['d']} | {R['target_S']} ({'= 2b' if R['target_S']==2*R['b'] else 'CONTROL 2b-1'}) | {R['seeds']} | {R['walks']} | {R['tstar_start_median']:.3f} | {R['tstar_best']:.4f} | {R['halfspace_reached']}")
