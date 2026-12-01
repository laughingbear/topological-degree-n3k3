// Referee's own forward RUP (DRUP) proof checker.  Usage: rupcheck formula.cnf proof.drup
// Every added lemma must follow from the formula plus the earlier lemmas by unit propagation (reverse unit
// propagation); the proof is accepted only if the empty clause is reached.  Deletion lines ("d ...") only remove
// clauses from propagation (top-level units are kept, which is sound: they are consequences of the formula).
// No RAT steps are accepted.  Exit code 0 and "s VERIFIED" iff the proof is a valid RUP refutation.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
using namespace std;
typedef vector<int> Cl;
static vector<Cl> cls; static vector<char> dead; static vector<vector<int> > watch; static vector<signed char> val;
static vector<int> trail; static size_t qhead = 0; static int nvars = 0; static bool unsat = false;
static unordered_map<string, vector<int> > idx;
static inline int li(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int value(int l) { int v = val[abs(l)]; return l > 0 ? v : -v; }
static void grow(int v) { if (v > nvars) { nvars = v; val.resize(v + 1, 0); watch.resize(2 * v + 2); } }
static void enqueue(int l) { val[abs(l)] = l > 0 ? 1 : -1; trail.push_back(l); }
static string key(Cl c) { sort(c.begin(), c.end()); return string((const char*)c.data(), c.size() * sizeof(int)); }
static bool propagate() {            // returns true on conflict
    while (qhead < trail.size()) {
        int l = trail[qhead++]; vector<int> &ws = watch[li(-l)]; size_t i = 0, j = 0;
        while (i < ws.size()) {
            int ci = ws[i++]; if (dead[ci]) continue; Cl &c = cls[ci];
            if (c[0] == -l) swap(c[0], c[1]);
            if (value(c[0]) > 0) { ws[j++] = ci; continue; }
            bool found = false;
            for (size_t k = 2; k < c.size(); k++) if (value(c[k]) >= 0) { swap(c[1], c[k]); watch[li(c[1])].push_back(ci); found = true; break; }
            if (found) continue;
            ws[j++] = ci;
            if (value(c[0]) < 0) { while (i < ws.size()) ws[j++] = ws[i++]; ws.resize(j); return true; }
            enqueue(c[0]);
        }
        ws.resize(j);
    }
    return false;
}
static void addclause(Cl c) {        // at top level
    sort(c.begin(), c.end()); c.erase(unique(c.begin(), c.end()), c.end());
    for (size_t i = 0; i + 1 < c.size(); i++) if (c[i] == -c[i + 1]) return;      // (sorted by value: check below instead)
    for (size_t i = 0; i < c.size(); i++) for (size_t j = i + 1; j < c.size(); j++) if (c[i] == -c[j]) return;
    for (int l : c) grow(abs(l));
    int id = cls.size(); cls.push_back(c); dead.push_back(0); idx[key(c)].push_back(id);
    Cl &d = cls[id]; size_t nf = 0; bool sat = false;
    for (size_t i = 0; i < d.size(); i++) { if (value(d[i]) > 0) sat = true; if (value(d[i]) >= 0) { swap(d[nf], d[i]); nf++; } }
    if (sat) { if (d.size() >= 2) { /* satisfied at top level forever: no watches needed */ } return; }
    if (nf == 0) { unsat = true; return; }
    if (nf == 1) { enqueue(d[0]); if (propagate()) unsat = true; return; }
    watch[li(d[0])].push_back(id); watch[li(d[1])].push_back(id);
}
static bool rup(const Cl &c) {
    size_t t0 = trail.size(); bool ok = false;
    for (int l : c) { grow(abs(l)); if (value(l) > 0) { ok = true; break; } if (value(l) == 0) enqueue(-l); }
    if (!ok) ok = propagate();
    for (size_t i = t0; i < trail.size(); i++) val[abs(trail[i])] = 0;
    trail.resize(t0); qhead = t0; return ok;
}
static bool readcl(FILE *f, Cl &c, bool &del) {
    c.clear(); del = false; char tok[64];
    while (fscanf(f, "%63s", tok) == 1) {
        if (tok[0] == 'c' || tok[0] == 'p') { int ch; while ((ch = fgetc(f)) != '\n' && ch != EOF); continue; }
        if (tok[0] == 'd') { del = true; continue; }
        int l = atoi(tok); if (l == 0) return true; c.push_back(l);
    }
    return false;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: rupcheck formula.cnf proof\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f) return 2; Cl c; bool del; grow(1); long n0 = 0, nl = 0, nd = 0;
    while (readcl(f, c, del)) { addclause(c); n0++; if (unsat) break; }
    fclose(f);
    if (unsat) { printf("c formula refuted by unit propagation alone (%ld clauses read)\ns VERIFIED\n", n0); return 0; }
    if (propagate()) { printf("s VERIFIED\n"); return 0; }
    f = fopen(argv[2], "r"); if (!f) return 2;
    while (readcl(f, c, del)) {
        if (del) { nd++; auto it = idx.find(key(c)); if (it != idx.end() && !it->second.empty()) { int id = it->second.back(); it->second.pop_back(); dead[id] = 1; } continue; }
        nl++;
        if (!rup(c)) { printf("c lemma %ld is not RUP\ns NOT VERIFIED\n", nl); return 1; }
        if (c.empty()) { unsat = true; break; }
        addclause(c); if (unsat) break;
    }
    fclose(f);
    if (unsat) { printf("c %ld formula clauses, %ld lemmas checked, %ld deletions\ns VERIFIED\n", n0, nl, nd); return 0; }
    printf("c proof ends without the empty clause (%ld lemmas)\ns NOT VERIFIED\n", nl); return 1;
}
