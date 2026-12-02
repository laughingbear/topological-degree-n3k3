"""Referee: brute force of the slot model (Lemma M) for every piece of Theorem G, V = 9 and 11.
No SAT solver, no pat.py.  Each fan's signs p, q(=sigma), tau are independent +-1 variables; the twist rules
of Lemma M are applied; a slot covers iff p = q = tau_{j+1} = -tau_j (twisted) and contributes twisted p.
Checks:
  Step 1  max Q_y = 2V-11-e3 (attained), and L5' consequences when Q_y = 2V-12 & e3 = 1
  Step 2  max Q_x = 2V-11-e-2 (attained), and L5 consequences when Q_x = 2V-12 & e-2 = 1
  Step 3  max B_3 = V-5 (attained), <= V-6 when sigma2 != sigma3; L4 consequences at B_3 = V-5
          same for B_-2 / L4'
  Final   sign logic over the 12 signs (own derivation of the hypotheses).
"""
import itertools, sys
import numpy as np

def fan_w(V, p, q, tau, path_j, y, eps, eps_apex, eps_dir):
    """w_y in C^(N): p,q,tau dicts of untwisted signs; eps dict k->+-1 (default 1)."""
    e = lambda k: eps.get(k % V, 1)
    tot = 0
    for j in path_j:
        j1 = (j + 1) % V
        pj = p[j] * eps_apex * e(j) * e(j1)
        qj = q[j] * eps_dir * e(j) * e(j1)
        tj = tau[j] * eps_apex * eps_dir * e(j)
        tj1 = tau[j1] * eps_apex * eps_dir * e(j1)
        if pj == qj == tj1 == -tj:
            tot += pj
    return tot

def all_signs(n):
    for bits in itertools.product((1, -1), repeat=n):
        yield bits

def step1(V):
    """fan of y=0: apex -1, direction 1.  Slots j=2..V-3; tau_k k=2..V-2.  Maps C^(x^a Z^c), Z={3,V-2}."""
    y = 0; slots = list(range(2, V - 2)); tks = list(range(2, V - 1))
    nP = len(slots); nS = len(tks); nT = len(tks)   # sigma_j for j=2..V-2 (sigma_{V-2} is not a slot of y but is e-2's); tau_k
    best = {0: -99, 1: -99}; viol = 0; eqcnt = 0; L5p_viol = 0
    for bits in all_signs(nP + nS + nT):
        p = dict(zip(slots, bits[:nP])); sig = dict(zip(tks, bits[nP:nP + nS])); tau = dict(zip(tks, bits[nP + nS:]))
        Qy = 0
        for a in (0, 1):
            for c in (0, 1):
                A = (-1) ** a; G = (-1) ** c
                eps = {3: G, V - 2: G}
                Qy += fan_w(V, p, sig, tau, slots, y, eps, 1, A)
        e3 = int(sig[2] == sig[3])
        best[e3] = max(best[e3], Qy)
        if Qy > 2 * V - 11 - e3: viol += 1
        if Qy == 2 * V - 12 and e3 == 1:
            eqcnt += 1
            # L5': tau_-3 = -p_-3 ; sigma_j = tau_{j+1} = -tau_j for j = 4..V-4 ; p_j = +1 there; sigma_-4 = tau_-3; sigma_-4 = -sigma_4 (odd V)
            ok = (-p[V - 3] * tau[V - 3] * sig[V - 3] == 1) and (sig[V - 3] != 1 or tau[V - 3] == -p[V - 3])
            for j in range(4, V - 3):
                ok &= (sig[j] == tau[j + 1] == -tau[j]) and p[j] == 1
            ok &= sig[V - 4] == tau[V - 3]
            if V % 2 == 1: ok &= sig[V - 4] == -sig[4]
            if not ok: L5p_viol += 1
    print(f'V={V} Step1: max Qy by e3: e3=0:{best[0]} (bound {2*V-11}), e3=1:{best[1]} (bound {2*V-12}); violations {viol}; '
          f'assignments with Qy=2V-12&e3=1: {eqcnt}, L5\' violations {L5p_viol}')
    return viol == 0 and L5p_viol == 0 and best[0] == 2 * V - 11 and best[1] == 2 * V - 12

def step2(V):
    """fan of x=1: apex 0=y, direction 2.  p'_j = sigma_j, q'_j = rho_j, tau'_k = [0,1,k,2], tau'_3 = -sigma_2.
    Slots j = 3..V-2; path 3..V-1.  Maps C^(y^a Z^c)."""
    x = 1; slots = list(range(3, V - 1)); tks = list(range(3, V))
    # variables: sigma_2 (for tau'_3), sigma_j j=3..V-2, rho_j j=3..V-2, tau'_k k=4..V-1
    nS = len(slots); nR = len(slots); nT = len(tks) - 1
    best = {0: -99, 1: -99}; viol = 0; eqcnt = 0; L5_viol = 0
    for bits in all_signs(1 + nS + nR + nT):
        s2 = bits[0]; sig = dict(zip(slots, bits[1:1 + nS])); rho = dict(zip(slots, bits[1 + nS:1 + nS + nR]))
        taup = dict(zip(range(4, V), bits[1 + nS + nR:])); taup[3] = -s2
        Qx = 0
        for a in (0, 1):
            for c in (0, 1):
                A = (-1) ** a; G = (-1) ** c
                eps = {3: G, V - 2: G}
                Qx += fan_w(V, sig, rho, taup, slots, x, eps, A, 1)
        em = int(sig[V - 3] == sig[V - 2])
        best[em] = max(best[em], Qx)
        if Qx > 2 * V - 11 - em: viol += 1
        if Qx == 2 * V - 12 and em == 1:
            eqcnt += 1
            ok = (sig[3] == s2) and (rho[3] * taup[4] * sig[3] == 1) and (sig[4] == taup[5] == -taup[4]) and rho[4] == 1
            if not ok: L5_viol += 1
    print(f'V={V} Step2: max Qx by e-2: e=0:{best[0]} (bound {2*V-11}), e=1:{best[1]} (bound {2*V-12}); violations {viol}; '
          f'assignments with Qx=2V-12&e-2=1: {eqcnt}, L5 violations {L5_viol}')
    return viol == 0 and L5_viol == 0 and best[0] == 2 * V - 11 and best[1] == 2 * V - 12

def step3(V, which):
    """Lemma B piece.  which='B3': fan of 3 (apex 2, dir 4), X = {V-2, 0, 1}, maps M and M^(X), M = C^(-2).
       which='Bm': fan of V-2 (apex V-3, dir V-1), X = {0,1,3}, maps C and C^(X).
       Variables: the fan's own p, q, tau in the first map (free)."""
    if which == 'B3':
        y = 3; X = {V - 2, 0, 1}; blockslot = 0
    else:
        y = V - 2; X = {0, 1, 3}; blockslot = 0
    slots = [(y + i) % V for i in range(2, V - 2)]; tks = [(y + i) % V for i in range(2, V - 1)]
    nP = len(slots); nT = len(tks)
    best = {0: -99, 1: -99}; viol = 0; eqcnt = 0; L4_viol = 0; branches = set()
    for bits in all_signs(2 * nP + nT):
        p = dict(zip(slots, bits[:nP])); q = dict(zip(slots, bits[nP:2 * nP])); tau = dict(zip(tks, bits[2 * nP:]))
        w1 = fan_w(V, p, q, tau, slots, y, {}, 1, 1)
        eps = {k: -1 for k in X}
        w2 = fan_w(V, p, q, tau, slots, y, eps, 1, 1)
        B = w1 + w2
        e = int(p[blockslot] == q[blockslot])
        best[e] = max(best[e], B)
        if B > V - 5 - (1 - e): viol += 1
        if B == V - 5:
            eqcnt += 1
            # L4: p = q = +1 at slot (0,1), and tau_1 = -tau_0
            ok = p[0] == 1 and q[0] == 1 and tau[1] == -tau[0]
            if not ok: L4_viol += 1
            branches.add(tau[1])
    print(f'V={V} Step3 {which}: max B by e: e=0:{best[0]} (bound {V-6}), e=1:{best[1]} (bound {V-5}); violations {viol}; '
          f'assignments with B=V-5: {eqcnt}, L4 violations {L4_viol}; tau_1 values at equality {sorted(branches)}')
    return viol == 0 and L4_viol == 0 and best[1] == V - 5 and best[0] == V - 6 and branches == {1, -1}

def final_logic():
    """Own derivation.  Signs: s2,s3,s4,sm4,sm3,sm2 (sigma), r3=[1,2,3,4], t0=[2,3,0,4], tp4=[0,1,4,2],
    pm3=[-1,0,-3,-2], tm3=[-1,0,-3,1], m1=[-3,-2,1,-1], m0=[-3,-2,0,-1].
    Hyp: L4: s2=s3=+1, [2,3,1,4]=r3 = -t0.  L4': sm3=sm2=+1, m1=-m0.  L5: r3*tp4*s3=+1, s4=-tp4.
    L5': tm3=-pm3, sm4=tm3, sm4=-s4.
    W1 lambdas: (r3, -t0, s3, tp4, s2); W2 lambdas: (sm2, -tm3, sm3, m1, pm3) with pm3 = -m0."""
    sols = []
    for s2, s3, s4, sm4, sm3, sm2, r3, t0, tp4, pm3, tm3, m1, m0 in itertools.product((1, -1), repeat=13):
        if pm3 != -m0: continue   # row identity
        hyp = (s2 == s3 == 1 and r3 == -t0 and sm3 == sm2 == 1 and m1 == -m0 and r3 * tp4 * s3 == 1 and s4 == -tp4
               and tm3 == -pm3 and sm4 == tm3 and sm4 == -s4)
        if not hyp: continue
        W1 = (r3, -t0, s3, tp4, s2); W2 = (sm2, -tm3, sm3, m1, pm3)
        sols.append((W1, W2))
    bad = [s for s in sols if not (len(set(s[0])) == 1 or len(set(s[1])) == 1)]
    print('final logic: assignments', len(sols), 'without totally cyclic window', len(bad), 'windows:', sols)
    return len(bad) == 0 and len(sols) == 2

if __name__ == '__main__':
    Vs = [int(a) for a in sys.argv[1:]] or [9]
    ok = final_logic()
    for V in Vs:
        ok &= step1(V); ok &= step2(V); ok &= step3(V, 'B3'); ok &= step3(V, 'Bm')
    print('ALL OK' if ok else 'SOME FAIL')
