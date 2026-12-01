# pattern-level probes with the authors' encoder pat.py (argv[1] = authors' code dir); my own choice of cases
import sys, time
sys.path.insert(0, sys.argv[1])
import pat
def run(V, U, dmax=None, note=''):
    h = len(U); b = (V - 3) // 2; need = h * (h - 1) // 2
    D, t = pat.best(V, U, dmax=dmax if dmax is not None else need + 3)
    mx = None if D is None else h * b - D
    print(f'V={V} b={b} h={h} U={U}: deficit D={D} pattern max={mx}  f={h*b-need}  h(V-2-h)/2={h*(V-2-h)/2}  '
          + ('' if D is None else ('ABOVE Conj R bound; ' if 2 * mx > h * (V - 2 - h) else '') + ('ABOVE depth-law f' if mx > h * b - need else '')) + f' {note} ({t:.0f}s)', flush=True)
which = sys.argv[2]
if which == 'cap':
    print('# meaning of "None" in the survey: rerun with a larger deficit cap')
    run(15, (0, 1, 2, 5), dmax=20, note='[survey: None, cap 8]'); run(15, (0, 1, 2, 3), dmax=24, note='[survey: None, cap 8]'); run(13, (0, 1, 2, 3), dmax=20, note='[survey: None]')
    run(13, (0, 1, 2, 3, 4), dmax=30, note='[survey: None]')
if which == 'R':
    print('# Conjecture R shapes (all gaps 1 or >= 3) not in the survey or worth re-running')
    for V, U in [(14, (0, 1, 4, 5, 8)), (17, (0, 1, 4, 5, 8)), (17, (0, 1, 4, 5, 9)), (18, (0, 1, 4, 5, 8)),
                 (15, (0, 1, 4, 5, 8, 9)), (15, (0, 1, 4, 5, 8, 11)), (15, (0, 1, 4, 5, 9, 10)), (15, (0, 1, 2, 5, 6, 9)), (15, (0, 1, 4, 5, 8, 12)),
                 (16, (0, 1, 4, 5, 8, 9)), (17, (0, 1, 4, 5, 8, 9))]:
        run(V, U)
