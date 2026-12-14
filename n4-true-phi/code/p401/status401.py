"""P401 status: per run, log lines, hits, checkpoint age, error tail. usage: python p401/status401.py"""
import os, glob, json, time
os.chdir('/sessions/mcp-1419026e835ccedc8331c763/.claude-science/hosted/state/cc/751879a682debfc2/compute/workdirs/wd_90c46fy9watzs1z9ekzrg0jjf5/work')
now = time.time()
for lf in sorted(glob.glob('p401/out/g401_*.log')):
    tag = lf[:-4]; L = open(lf).read().splitlines()
    hits = [json.loads(x) for x in open(tag + '.json.hits.jsonl')] if os.path.exists(tag + '.json.hits.jsonl') else []
    ck = json.load(open(tag + '.json')) if os.path.exists(tag + '.json') else None
    age = now - max(os.path.getmtime(f) for f in [lf] + ([tag + '.json'] if ck else []))
    done = any(l.startswith('steps') for l in L)
    err = open(tag + '.err').read().strip()[-300:] if os.path.exists(tag + '.err') else ''
    print(os.path.basename(tag), 'DONE' if done else 'running?', 'last write %.0f s ago' % age,
          '| ckpt elapsed %s steps %s' % ((round(ck['elapsed']) if ck and 'elapsed' in ck else '-'), (ck['steps'] if ck else '-')),
          '| hits', [(h['v']['game'], h['elapsed']) for h in hits], '| best', (ck or {}).get('best_v'))
    if done: print('   ', [l for l in L if l.startswith('steps')][0][:200])
    if err: print('   ERR:', err)
