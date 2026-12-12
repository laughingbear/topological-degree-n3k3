"""Cross-check of P386 Lemma 1 and (L_iso) with the P385 library (independent of p386/book386.py).
usage: python3 check386.py STATES.json KILLWALK.json LOG"""
import sys, os, json, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import face385 as F
W = F.W
stf, kwf, logf = sys.argv[1:4]
L = open(logf, 'w'); L.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
def one(fc):
    A = fc.A; n = collections.Counter(); n3iso = 0
    for f in fc.blocks:
        c = A[f]['c']; n[c] += 1
        if c == 3 and not any(Q is not None for Q in A[f]['ports'].values()): n3iso += 1
    eR = [fc.c0[('R', r)] - len(fc.runs[r]) for r in range(len(fc.runs))]
    rhs = n[3] - n[1] - 2 * n[0] + sum(eR) - 1
    slack = (n[1] + 2 * n[0] - sum(eR) + 2) - n3iso
    return dict(ok=(rhs == fc.U0), n3=n[3], n3iso=n3iso, epos=sum(1 for e in eR if e > 0), slack=int(slack), U0=fc.U0,
                n3port=n[3] - n3iso)
t = collections.Counter(); sl = collections.Counter(); TIX = {}; tight = collections.Counter()
for row in json.load(open(stf))['kept']:
    N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
    r = one(F.Face(np.array(row['chi'], dtype=np.int8), N, tix))
    t['states'] += 1; t['identity ok'] += r['ok']; t['n3'] += r['n3']; t['n3_iso'] += r['n3iso']; t['runs e_R > 0'] += r['epos']
    t['L_iso holds'] += r['slack'] >= 0; sl[r['slack']] += 1
    t['U0 <= n3_port + 1'] += r['U0'] <= r['n3port'] + 1
    if r['slack'] == 0: tight[(r['U0'], r['n3port'])] += 1
L.write('census: %s\n' % json.dumps(dict(t)))
L.write('slack distribution (top): %s\n' % sorted(sl.items())[:8])
L.write('slack-0 states by (U0, n3 with a port): %s\n' % sorted(tight.items()))
wk = json.load(open(kwf)); seen = set(); tk = collections.Counter(); N = wk['N']; tix = W.tix_of(N)
for x in wk['kills']:
    v = tuple(x['vec'])
    if v in seen: continue
    seen.add(v); r = one(F.Face(np.array(x['vec'], dtype=np.int8), N, tix))
    tk['states'] += 1; tk['identity ok'] += r['ok']; tk['L_iso holds'] += r['slack'] >= 0; tk['n3_iso=%d' % r['n3iso']] += 1
L.write('kills: %s\n' % json.dumps(dict(tk))); L.close(); print(open(logf).read())
