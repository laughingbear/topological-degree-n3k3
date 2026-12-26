import subprocess,os,sys
L=['pattern '+l for l in open('snap/F.pat').read().split('pattern ')[1:]]
S=10**7; env={**os.environ,'DMG':'%d,%d,%d'%(S,2*S,3*S),'OMP_NUM_THREADS':'2'}
def ok(P,unc):
    open('pr.pat','w').writelines(P); e=dict(env); 
    if unc: e['UNCLEAN']='1'
    try: r=subprocess.run(['./sf4','fix','pr.pat','wf.txt','eps','0','stopbelow','0','want','1'],capture_output=True,text=True,env=e,timeout=60)
    except subprocess.TimeoutExpired: return False
    return 'FIXED' in r.stdout and int(r.stdout.split('least total')[1].split()[0])>=0
key=lambda l:(-int(l.split('nodes ')[1].split()[0]),-l.count('\n'))
keep=sorted(L,key=key); i=0
while i<len(keep):
    Q=keep[:i]+keep[i+1:]
    if ok(Q,False) and ok(Q,True): keep=Q
    else: i+=1
print(len(L),'->',len(keep),'with unclean',ok(sorted(keep,key=lambda l:int(l.split()[1])),True)); open('snap/F2.pat','w').writelines(sorted(keep,key=lambda l:int(l.split()[1])))
