from sat_batch import maximum
import sys
j = sys.argv[1]
if j == 'r3': print('RUNG3 k=7,8:', {k: maximum(8, k, 'win', 2*k+1) for k in (7, 8)})
if j == 'oct_cyc': print('OCTAGON CLOSED m=3..8:', {m: maximum(8, m, 'cyc', 4*(m//2) - (1 if m % 2 == 0 else 0)) for m in range(3, 9)})
if j == 'pent_cyc2': print('PENTAGON CLOSED m=10,11:', {m: maximum(5, m, 'cyc', 2*(m//2)) for m in (10, 11)})
