import re,subprocess,os,time,sys
src='/home/claude/lean707/proj'; out='/home/claude/lean707/B362/out'
path=[p for p in open('/tmp/lp').read().strip().split(':') if p!=src+'/.lake/build/lib/lean']
env=dict(os.environ,PATH='/opt/lean/lean-4.37.1-linux/bin:'+os.environ['PATH'],LEAN_PATH=':'.join([out]+path))
order=[]
def visit(m):
    if m in order: return
    f=f'{src}/{m.replace(".","/")}.lean'
    if not os.path.exists(f): return
    for l in open(f):
        for d in re.findall(r'^(?:public )?import (?:all )?(\S+)',l): visit(d)
    order.append(m)
visit('StraightSph.Rays'); print(order,flush=True)
for m in order:
    o=f'{out}/{m.replace(".","/")}.olean'; os.makedirs(os.path.dirname(o),exist_ok=True)
    if os.path.exists(o): continue
    t=time.time(); r=subprocess.run(['lean','-o',o,f'{m.replace(".","/")}.lean'],cwd=src,env=env,capture_output=True,text=True)
    print(m,'exit',r.returncode,round(time.time()-t),'s',(r.stdout+r.stderr)[-900:],flush=True)
    if r.returncode: sys.exit(1)
print('ALL DONE')
