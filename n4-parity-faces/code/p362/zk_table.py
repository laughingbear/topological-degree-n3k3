"""F5 and F* LP values on Z_k (primal construction) for k = 3..K."""
import sys, os, time
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
import f5lib
K = int(sys.argv[1]); t0 = time.time()
for k in range(3, K + 1):
    N = 2 * k + 2; g = f5lib.zk(N); v5 = f5lib.phi(g, 'F5'); vs = f5lib.phi(g, 'Fstar') if k <= 16 else float('nan')
    print(f'k {k:2d} V {N+1:2d} k^2 {k*k:4d} F5 {v5:8.3f} (k^2-k+1 = {k*k-k+1}) Fstar {vs:8.3f} (2k^2-8k+13 = {2*k*k-8*k+13})  {time.time()-t0:.0f}s', flush=True)
