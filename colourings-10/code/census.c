// Exhaustive colouring census on oriented simplicial 3-spheres with V <= 12 vertices.
// For every sphere: every 5-colouring up to permutation of the colours (restricted growth strings), i.e. every simplicial
// map K -> boundary of the 4-simplex up to its symmetries (which change the degree only by a sign).
// Degree = signed number of facets coloured {0,1,2,3}: eps_F * sign(permutation sorting the colours along F sorted).
// Output per sphere: index, max |deg| over all colourings, bestND = max |deg| over facet-injective colourings (every facet gets 4
// distinct colours; 0 also when there are none -- code/ndsplit.py separates those cases), and the bitmask of all |deg| values attained (all colourings).  Usage: census FILE from to
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXF 64
#define MAXV 12
static int V, nf, fac[MAXF][4], eps[MAXF];
static int byLast[MAXV][MAXF], nByLast[MAXV];
static int col[MAXV];
static int bestAll, bestND; static unsigned long long maskAll, maskND;
static int bestAllCol[MAXV], bestNDCol[MAXV];
static int contrib(int f, int *nondeg) {
    int c[4]; for (int i = 0; i < 4; i++) c[i] = col[fac[f][i]];
    int seen = 0; for (int i = 0; i < 4; i++) seen |= 1 << c[i];
    if (__builtin_popcount(seen) != 4) { *nondeg = 0; return 0; }
    if (seen & 16) return 0;                       // facet coloured with colour 4: not a preimage of {0,1,2,3}
    int s = 1; for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) if (c[i] > c[j]) s = -s;
    return eps[f] * s;
}
static void dfs(int v, int used, int deg, int nd) {
    if (used + (V - v) < 5) return;                 // all five colours must be used (else degree 0)
    if (v == V) {
        int a = deg < 0 ? -deg : deg;
        maskAll |= 1ULL << a; if (a > bestAll) { bestAll = a; memcpy(bestAllCol, col, sizeof col); }
        if (nd) { maskND |= 1ULL << a; if (a > bestND) { bestND = a; memcpy(bestNDCol, col, sizeof col); } }
        return;
    }
    int top = used < 5 ? used : 4;
    for (int c = 0; c <= top; c++) {
        col[v] = c; int d = deg, n = nd;
        for (int k = 0; k < nByLast[v]; k++) d += contrib(byLast[v][k], &n);
        dfs(v + 1, used > c ? used : c + 1, d, n);
    }
}
int main(int argc, char **argv) {
    FILE *fp = fopen(argv[1], "r"); long from = atol(argv[2]), to = atol(argv[3]); long N;
    if (fscanf(fp, "%ld", &N) != 1) return 1;
    V = argc > 4 ? atoi(argv[4]) : 10;
    for (long s = 0; s < N && s < to; s++) {
        if (fscanf(fp, "%d", &nf) != 1) return 2;
        for (int f = 0; f < nf; f++) if (fscanf(fp, "%d %d %d %d %d", &fac[f][0], &fac[f][1], &fac[f][2], &fac[f][3], &eps[f]) != 5) return 3;
        if (s < from) continue;
        memset(nByLast, 0, sizeof nByLast);
        for (int f = 0; f < nf; f++) { int m = fac[f][3]; byLast[m][nByLast[m]++] = f; }   // facets are sorted
        bestAll = bestND = 0; maskAll = maskND = 0;
        dfs(0, 0, 0, 1);
        printf("%ld %d %d %d %llx %llx", s, nf, bestAll, bestND, maskAll, maskND);
        printf(" A="); for (int i = 0; i < V; i++) printf("%d", bestAllCol[i]);
        printf(" N="); for (int i = 0; i < V; i++) printf("%d", bestND ? bestNDCol[i] : 9);
        printf("\n");
    }
    return 0;
}
