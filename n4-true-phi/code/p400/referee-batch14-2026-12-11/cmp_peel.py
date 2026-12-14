"""compare own item2 rows with the authors' shipped peel395 rows (same state names), and list gaps >= 4"""
import json, sys, collections
PKG=sys.argv[1]; mine=json.load(open(sys.argv[2]))
theirs={}
for p in ('peel395_part0.json','peel395_part1.json'):
    for r in json.load(open(PKG+'/out/p394/'+p))['rows']: theirs[(r['group'],r['name'])]=r
# group naming: theirs census/kill/bound/ref with names census#i, kill#n, file:topj / file:bestj, ref names
by_name=collections.defaultdict(list)
for (g,n),r in theirs.items(): by_name[n].append(r)
agree=collections.Counter(); diffs=[]
for r in mine:
    cand=by_name.get(r['name'])
    if not cand: agree['not in theirs']+=1; continue
    t=cand[0]
    same=all(t[a]==r[b] for a,b in (('game','game'),('gP1','gP1'),('R1','R1'),('gPk','gPk'),('Rk','Rk')))
    agree['same' if same else 'DIFF']+=1
    if not same: diffs.append((r['name'],{a:(t[a],r[a]) for a in ('game','gP1','R1','gPk','Rk')}))
print('compared with shipped peel395 rows (by state name):',dict(agree))
for d in diffs[:10]: print('  DIFF',d)
big=[r for r in mine if r['gap1']>=4 or r['gapk']>=4]
print('states with gap >= 4: %d'%len(big))
for r in big[:40]: print('  ',r['group'],r['name'],'k',r['k'],'game',r['game'],'gP1+R1',r['gP1'],r['R1'],'gap1',r['gap1'],'gPk+Rk',r['gPk'],r['Rk'],'gapk',r['gapk'],'in theirs:',r['name'] in by_name)
