"""t1b_step.py (P442 T1b): numeric check of the step's ingredients at the lifting level, exact maxima (RC2) on fixed chirotopes.
usage: python3 t1b_step.py STARTS_JSON NS SEED PER_START OUT.jsonl
For each chirotope g on N labels: g_R = labels 0..N-3, g_L = labels 2..N-1.
checks  (S1L) l_L(g) <= l_L(g_R)+kappa   (S1R) l_R(g) <= l_R(g_L)+kappa   (EL) Phi(g) <= Phi(g_L)+l_L(g)   (ER) Phi(g) <= Phi(g_R)+l_R(g)"""
import sys, json, random, itertools, time
from p442lib import *
starts_f, Ns, seed, per, out = sys.argv[1], [int(x) for x in sys.argv[2].split(',')], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = random.Random(seed); starts = [s for s in json.load(open(starts_f)) if s['N'] in Ns]
t0 = time.time(); nchk = 0; fails = 0; ncore = 0; seen = set(); tight = 0
def one(N, chi, name):
    global nchk, fails, ncore, tight
    mk = to_mask(chi, N)
    if mk in seen: return
    seen.add(mk); n = N - 1
    q = quantities(N, chi); cR = minor(chi, range(N - 2)); cL = minor(chi, range(2, N))
    qR = quantities(N - 2, cR); qL = quantities(N - 2, cL)
    k = q['kappa']; xL = q['lL'] - (n - 2); xR = q['lR'] - (n - 2)
    chk = dict(S1L=q['lL'] <= qR['lL'] + k, S1R=q['lR'] <= qL['lR'] + k, EL=q['phi'] <= qL['phi'] + q['lL'], ER=q['phi'] <= qR['phi'] + q['lR'])
    marg = max(q['phi'] - B(n), q['phi'] + max(q['lL'], q['lR']) - tau(n))
    core = (xL > 0 and 2 - k < xR < 2 * xL + k - 2) or (xR > 0 and 2 - k < xL < 2 * xR + k - 2)
    nchk += 1; fails += not all(chk.values()); ncore += core; tight += (marg == 0)
    jlog(out, dict(N=N, name=name, mask=mk, U=q['U'], phi=q['phi'], lL=q['lL'], lR=q['lR'], c=q['c'], kappa=k, xL=xL, xR=xR,
                   phiR=qR['phi'], lL_R=qR['lL'], phiL=qL['phi'], lR_L=qL['lR'], checks=chk, margin=marg, core=core))
for s in starts:
    N = s['N']; chi = chi_from_mask(N, int(s['mask'], 16)); assert gp_ok_all(chi, N)
    one(N, dict(chi), s['name'])
    T = list(itertools.combinations(range(N), 3)); done = 0; acc = 0
    while done < per:
        t = rng.choice(T); chi[t] = -chi[t]
        if not gp_ok_through(chi, N, t): chi[t] = -chi[t]; continue
        acc += 1
        if acc % 2 == 0: one(N, dict(chi), s['name'] + ' +%d flips' % acc); done += 1
    print(s['name'], 'done', nchk, 'fails', fails, 'core', ncore, 'tight', tight, round(time.time() - t0), 's', flush=True)
print('# T1b total chirotopes', nchk, 'FAILURES', fails, 'in core case', ncore, 'C_max margin 0', tight, 'sec', round(time.time() - t0))
