import sys; sys.argv=['check2.py','../out/cert43.json','4','3','none']
exec(open('check2.py').read().split("if __name__=='__main__':")[0])
import gzip
with gzip.open('../out/track43.cnf.gz','wt',compresslevel=3) as f:
    f.write('p cnf %d %d\n'%(len(VAR),len(CNF)))
    for c in CNF: f.write(' '.join(map(str,c))+' 0\n')
with open('../out/track43_names.txt','w') as f:
    for S,v in VAR.items(): f.write('%d %s\n'%(v,' '.join(S)))
print('written')
