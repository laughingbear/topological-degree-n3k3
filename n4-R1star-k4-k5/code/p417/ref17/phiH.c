/* Exact Phi_H (and any 'at most two sign changes on given cyclic lists' program) by iterative deepening on the number of
   flips m_v = iota_v * eta_v = -1.  Branching: pick a violated list; a solution must flip at least one still-free variable in it
   (all free variables are currently unflipped); branch on which (earlier choices are then fixed unflipped).  Lower bound: greedy
   packing of violated lists with pairwise disjoint free sets.  Pure integer search, no floating point.
   stdin: U L / iota_0..iota_{U-1} / then L lines: len idx_1 .. idx_len (cyclic order).  stdout: D d nflips idx... nodes count */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXU 512
#define MAXL 20000
int U, L, iota[MAXU], len[MAXL], *idx[MAXL];
int flip[MAXU], keep[MAXU];
long long nodes = 0, nodecap = -1;
int nfl;
static int violated(int c) {
    int m = len[c], ch = 0;
    int first = iota[idx[c][0]] * (flip[idx[c][0]] ? -1 : 1), prev = first;
    for (int t = 1; t < m; t++) { int v = idx[c][t]; int e = iota[v] * (flip[v] ? -1 : 1); if (e != prev) ch++; prev = e; }
    if (prev != first) ch++;
    return ch > 2;
}
int used[MAXU];
static int dfs(int d) {
    nodes++;
    if (nodecap > 0 && nodes > nodecap) return -1;
    int best = -1, bestfree = 1 << 30, nviol = 0;
    static int viol[MAXL]; 
    for (int c = 0; c < L; c++) if (violated(c)) {
        int fr = 0; for (int t = 0; t < len[c]; t++) { int v = idx[c][t]; if (!flip[v] && !keep[v]) fr++; }
        if (fr == 0) return 0;
        viol[nviol++] = c;
        if (fr < bestfree) { bestfree = fr; best = c; }
    }
    if (nviol == 0) return 1;
    if (nfl >= d) return 0;
    /* lower bound: greedy disjoint packing, smallest free sets first (simple pass in order of free count) */
    memset(used, 0, sizeof(int) * U);
    int lb = 0;
    for (int pass = 1; pass <= 6 && lb + nfl <= d; pass++)
        for (int q = 0; q < nviol; q++) {
            int c = viol[q], fr = 0, clash = 0;
            for (int t = 0; t < len[c]; t++) { int v = idx[c][t]; if (!flip[v] && !keep[v]) { fr++; if (used[v]) clash = 1; } }
            if (fr != pass || clash) continue;
            for (int t = 0; t < len[c]; t++) { int v = idx[c][t]; if (!flip[v] && !keep[v]) used[v] = 1; }
            lb++;
        }
    if (nfl + lb > d) return 0;
    int c = best, cand[64], nc = 0;
    for (int t = 0; t < len[c]; t++) { int v = idx[c][t]; if (!flip[v] && !keep[v]) cand[nc++] = v; }
    int r = 0;
    for (int q = 0; q < nc && r == 0; q++) {
        int v = cand[q];
        flip[v] = 1; nfl++;
        r = dfs(d);
        if (r == 1) return 1;
        flip[v] = 0; nfl--;
        keep[v] = 1;
    }
    for (int q = 0; q < nc; q++) keep[cand[q]] = 0;
    return r;
}
int main(int argc, char **argv) {
    if (argc > 1) nodecap = atoll(argv[1]);
    if (scanf("%d %d", &U, &L) != 2) return 1;
    for (int v = 0; v < U; v++) scanf("%d", &iota[v]);
    for (int c = 0; c < L; c++) { scanf("%d", &len[c]); idx[c] = malloc(sizeof(int) * len[c]); for (int t = 0; t < len[c]; t++) scanf("%d", &idx[c][t]); }
    for (int d = 0; d <= U; d++) {
        memset(flip, 0, sizeof flip); memset(keep, 0, sizeof keep); nfl = 0;
        int r = dfs(d);
        if (r == -1) { printf("CAP %d %lld\n", d, nodes); return 2; }
        if (r == 1) {
            printf("D %d %d", d, nfl);
            for (int v = 0; v < U; v++) if (flip[v]) printf(" %d", v);
            printf(" nodes %lld\n", nodes);
            return 0;
        }
    }
    printf("NONE\n"); return 3;
}
