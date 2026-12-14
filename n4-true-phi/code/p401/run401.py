import sys, os, subprocess
W0 = '/sessions/mcp-1419026e835ccedc8331c763/.claude-science/hosted/state/cc/751879a682debfc2/compute/workdirs/wd_90c46fy9watzs1z9ekzrg0jjf5/work'; os.chdir(W0)
sd, N, secs, seeds = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
PKG = 'p400/batch14-review-2026-12-11'; tag = 'p401/out/g401_N%s_s%s' % (N, sd)
a = ['p401/search401.py', PKG, 'game', N, secs, sd, tag + '.json', tag + '.log', seeds, '-1e9', '0']
open(tag + '.cmd', 'w').write('python ' + ' '.join(a) + '\n')
r = subprocess.run([sys.executable] + a, stdout=subprocess.DEVNULL, stderr=open(tag + '.err', 'w'))
print('rc', r.returncode)
