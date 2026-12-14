
"""P417 PH6(a) (POST-HOC): LP max-min versions of the deletion rules on fixed sets.  Floats (HiGHS); excesses get the exact primal check of walkLP417.
usage: python ph6_lpmm417.py STARTS.json LOG SVIOLATOR_CHI"""
import sys, os, json, itertools, collections, subprocess, importlib
MY = os.path.dirname(os.path.abspath(__file__))
STARTS, LOGP, SV = sys.argv[1], sys.argv[2], sys.argv[3]
out = open(LOGP, 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
P('# cmd: ' + ' '.join(sys.argv))
S = json.load(open(STARTS)) + [dict(name='S-violator', chi=SV)]
def load(obj, N):
    sys.argv = ['walkLP417.py', obj, str(N), '0', '1', STARTS, '/tmp/ph6_%s_%d' % (obj, N)]
    import importlib.util
    spec = importlib.util.spec_from_file_location('wlp_%s_%d' % (obj, N), os.path.join(MY, 'walkLP417.py')); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
for obj in ('R', 'V'):
    for N in (8, 9, 10):
        m = load(obj, N); h = collections.Counter(); worst = None
        for x in S:
            chi = [1 if c == '+' else -1 for c in m.prefix(x['chi'])]; sc, info = m.evaluate(chi)
            v = sc[0]; h[round(v, 3)] += 1
            if worst is None or v > worst[0]: worst = (v, x['name'])
            if v > 1e-6:
                if info is None: _, info = m.evaluate(chi, True)
                ex, den, xq = m.exact_point(info); P('   EXCESS obj %s N %d %s: LP - (n-2) = %.6f; exact rational point gives %s' % (obj, N, x['name'], v, ex))
        P('obj %s N %d (%d chirotopes): max LP max-min - (n-2) = %.4f at %s; top of histogram %s' % (obj, N, len(S), worst[0], worst[1], dict(sorted(h.items())[-6:])))
