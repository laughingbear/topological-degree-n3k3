"""P420 part A pipeline (NOTE 3, 20:19 PT): N = 9 enumeration (ext420b, 128-bit) then exact LP + maximum packing (lib420) on every dump.
usage: python p420/pipe420.py   (cwd work/)"""
import sys, os, subprocess, time, json, collections
sys.path.insert(0, 'p420'); from lib420 import *
J = open('p420/out/jobs420.cmd', 'a')
def run_bg(cmd, out):
    J.write('%s  %s > %s\n' % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), ' '.join(cmd), out)); J.flush()
    return subprocess.Popen(cmd, stdout=open(out, 'w'), stderr=subprocess.STDOUT)
jobs = [run_bg(['p420/ext420b', '2', '0', 'p420/out/n9T15', '1', '1', '15'], 'p420/out/ext420b_T15_part0.log'),
        run_bg(['p420/ext420b', '2', '1', 'p420/out/n9T15', '1', '1', '15'], 'p420/out/ext420b_T15_part1.log'),
        run_bg(['p420/ext420b', '1', '0', 'p420/out/n9share50', '1', '50', '13'], 'p420/out/ext420b_share50_part0.log')]
for p in jobs: p.wait()
ana = []
for d in ('n9T15_part0', 'n9T15_part1', 'n9share50_part0'):
    ana.append(run_bg([sys.executable, 'p420/ana420.py', 'p420/out/%s.dump' % d, d], 'p420/out/ana420_%s.stdout' % d))
for p in ana: p.wait()
print('pipeline done')
