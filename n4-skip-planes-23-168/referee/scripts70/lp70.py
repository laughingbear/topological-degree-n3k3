# Leading-order LP (lp69 + Lemma D octants) with Fable round-9 sigma/tau constraints; iterate kappa'
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from lp69b import *      # brings solve, octs, fr
def sig(kx, with_tau=False, tauB=None):
    def f(le, ab, sa):
        ab({'x2': 1, 'sg': -1}, {'a': 1}); ab({'x2': 1, 'sg': -1}, {'b': 1})
        ab({'sg': 1}, {}, kx/2)
        if with_tau:
            ab({'x2': 1, 'tau': -1}, {'a': 1}); ab({'x2': 1, 'tau': -1}, {'b': 1})
            if tauB is not None: ab({'tau': 1}, {}, tauB)
    return f
base, _ = solve([octs]); print('octants only: max x =', fr(base), base)
for qs in (True, False):
    kx = 9/32
    for it in range(30):
        m, s = solve([octs, sig(kx)], qside=qs, refined=qs)
        if abs(m - kx) < 1e-10: break
        kx = min(kx, m)
    print(f'qside={qs}: sigma-constraints, fixed point kappa_x = {fr(kx)} ({kx:.6f}) -> kappa = {kx/2:.6f}  (9/64 = {9/64:.6f})')
m, s = solve([octs, sig(9/32)]); print('one step with kappa_x=9/32:', fr(m), m, s)
m, s = solve([octs, sig(0)]); print('sigma = 0 (Theorem E regime):', fr(m), m)
for tb in (None, 0.25, 0.125, 0.0):
    m, s = solve([octs, sig(9/32, True, tb)]); print('with tau, |tau|<=', tb, ':', fr(m), m)
print('scan: LP max x vs bound c on |sigma| (leading order, V^2=1)')
for c in (0, 1/64, 1/32, 3/64, 1/16, 5/64, 9/64):
    def f(le, ab, sa, c=c):
        ab({'x2': 1, 'sg': -1}, {'a': 1}); ab({'x2': 1, 'sg': -1}, {'b': 1}); ab({'sg': 1}, {}, c)
    m, s = solve([octs, f]); print(f'  c={fr(c)}: max x = {fr(m)}  (1/4 + c/2 = {fr(0.25 + c/2)})')
