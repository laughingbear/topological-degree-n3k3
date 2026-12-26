import subprocess,sys,random,pickle,time,collections
fn=sys.argv[1];T=float(sys.argv[2]);out=sys.argv[3]
L=open(fn).read().split('\n');hd=L[0].split();nv=int(hd[2]);tags=pickle.load(open(fn+'.tags','rb'))
cur=[int(x) for x in open(fn.replace('.cnf','.core')).read().split()]
def run(ids,seed,lim=20):
    with open('/tmp/shr.cnf','w') as f: f.write(f'p cnf {nv} {len(ids)}\n'+'\n'.join(L[i+1] for i in ids)+'\n')
    r=subprocess.run(['./core','/tmp/shr.cnf',str(seed),str(lim)],capture_output=True,text=True)
    if not r.stderr.startswith('UNSAT'): return None
    return [ids[int(x)] for x in r.stdout.split()]
t0=time.time();s=0
while time.time()-t0<T*0.4:
    s+=1;ids=cur[:];random.Random(s).shuffle(ids);n=run(ids,s)
    if n and len(n)<len(cur): cur=n
print('after reseeding',len(cur))
ch=max(1,len(cur)//10)
while time.time()-t0<T:
    i=0;prog=False
    while i<len(cur) and time.time()-t0<T:
        n=run(cur[:i]+cur[i+ch:],s,5);s+=1
        if n is not None: cur=n;prog=True
        else: i+=ch
    if ch==1 and not prog: break
    ch=max(1,ch//2)
print('core',len(cur),collections.Counter(tags[i] for i in cur),'vars',len({abs(int(x)) for i in cur for x in L[i+1].split()[:-1]}))
with open(out,'w') as f: f.write(f'p cnf {nv} {len(cur)}\n'+'\n'.join(L[i+1] for i in cur)+'\n')
pickle.dump([(tags[i],[int(x) for x in L[i+1].split()[:-1]]) for i in cur],open(out+'.pkl','wb'))
