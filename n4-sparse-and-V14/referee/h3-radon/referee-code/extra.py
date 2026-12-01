# Extra experiments (referee's encoder, CaDiCaL 1.9.5): what the (R) clauses do, and the R3/R4 pattern beyond V = 10.
import itertools, sys, time
from myenc import MyEnc, solve
from my_results import classes, near
def st(V, U, K, radon=True, gp=()):
    E = MyEnc(V)
    if radon: E.radon()
    for six in gp: E.gp(six)
    E.demand(U, K); t = time.time(); r = 'SAT' if solve(E, 'cd19')[0] else 'UNSAT'; return r
allsix = lambda V: list(itertools.combinations(range(V), 6))
print('X1. pairs, K = 2b, ALL GP relations, with and without (R)  [without (R) = no half-space hypothesis: background README sec. 5 says maps with S = 2b exist exactly at even V, even distance]')
for V in (7, 8, 9, 10):
    for dist in range(1, V // 2 + 1): print(f'  V={V} distance={dist}: all GP + (R): {st(V, (0, dist), 2*((V-3)//2), True, allsix(V))} | all GP, no (R): {st(V, (0, dist), 2*((V-3)//2), False, allsix(V))}', flush=True)
print('X2. triples, K = 3b - 1, NO GP: with (R) / without (R), V = 12, 14  (R4 states this only for V = 8, 10)')
for V in (12, 14):
    for U in classes(V, 3): print(f'  V={V} U={U}: (R) only: {st(V, U, 3*((V-3)//2)-1)} | nothing at all (signs only): {st(V, U, 3*((V-3)//2)-1, False)}', flush=True)
print('X3. pairs, K = 2b at V = 12, 14, 16 (R3 states the pattern for V = 7..10): (R) only; + GP inside pair+-2; + all GP')
for V in (11, 12, 13, 14, 16):
    for dist in range(1, V // 2 + 1):
        U = (0, dist); K = 2 * ((V - 3) // 2); r = st(V, U, K); out = f'  V={V} distance={dist}: (R) only: {r}'
        if r == 'SAT':
            S = near(U, V, 2); r = st(V, U, K, True, itertools.combinations(S, 6)); out += f' | +GP inside pair+-2 ({len(S)} of {V} pts): {r}'
            if r == 'SAT': out += f' | +all GP: {st(V, U, K, True, allsix(V))}'
        print(out, flush=True)
print('X4. triples at V = 12, K = 3b - 2 = 10 (one above the bound 3b - 3 = 9): the ladder of R4')
V = 12
for U in classes(V, 3):
    K = 10; r = st(V, U, K); out = f'  V={V} U={U}: (R) only: {r}'
    if r == 'SAT':
        for rad in (1, 2):
            S = near(U, V, rad); r = st(V, U, K, True, itertools.combinations(S, 6)); out += f'; +GP dist<={rad} ({len(S)} of {V} pts): {r}'
            if r == 'UNSAT': break
        else: out += f'; +all GP: {st(V, U, K, True, allsix(V))}'
    print(out, flush=True)
