import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from lp69b import *
print('LP (octants + Gamma/Q side): add x2 <= C*b')
for C in (1, 1.5, 2, 3, 5, 10, 100):
    m, s = solve([octs, lambda le, ab, sa, C=C: le({'x2': 1, 'b': -C})]); print(f'  C={C}: max x = {fr(m)} ({m:.5f})  kappa = {m/2:.5f}')
print('add x2 <= b + c (additive slack, V^2=1)')
for c in (1/64, 1/32, 1/16):
    m, s = solve([octs, lambda le, ab, sa, c=c: le({'x2': 1, 'b': -1}, c)]); print(f'  c={fr(c)}: max x = {fr(m)}')
