# P411 — no great-circle piercing identity (Fable's P409 suggestion (a)): the crossing window is linearly independent of the other windows (2026-12-12, 11:53–11:55 PT, Opus 5.5)

**Status: UNREVIEWED.** Prereg `math-lab/g1arch/prereg11.txt`: P411 at 11:53 (stamp first typed as 11:55 by mistake; corrected in a note), result 11:55. Code and logs: `math-lab/p411/` (archive `p411_code_logs.tar.xz`, SHA256 e2b2a345…6d36). Context: `claude/results/topdeg-P409-peeling-fails-2026-12-12.md` §4.2, §5(a).

## Setup (own driver `circ411.py`)
For arc j = (g_{j−1}, g_j) and every arc i with |i − j| ≥ 2 that crosses the plane of g_{j−1}, g_j:
- The crossing point is p = a g_{i−1} + b g_i = x g_{j−1} + y g_j, with a, b > 0.
- **Window** of p: A = arc j (x, y > 0); N = −arc j (x, y < 0; exactly the crossing pairs); W1 (x > 0 > y); W2 (x < 0 < y).
- **Over/under** o = sign(a h_{i−1} + b h_i − x h_{j−1} − y h_j). This is the lifted arc i against the lifted great circle of arc j at p.
- **Side** d = sign det(g_{j−1}, g_j, g_i).
- Per (j, h) there are 8 sums Q_{w, side} = Σ d·o, by window and by whether arc i comes before or after j.

**Convention check:** Σ_j −Q_{N, before}(j, h) = X(h) exactly (the batch-15 library) on 350/350 tests. So for crossing pairs, o = η and ι = −d.

**Test.** 200 random h for each path and arc. The invariant integer combinations are the exact rational null space of the centred sample matrix. A true invariant must lie in it, so the absence of one is definitive for each tested arc.

## Result (`p411/out/sum411.log`)
1,849 (path, arc) cases: 3 Theorem C paths (k = 3, 4, 5), the 4 P409 failing paths (P408 k = 4 #7, #13, #47, #50), all 100 P408 k = 4 paths, and 100 random N = 10 paths.
- **No multi-window invariant on any arc.**
- The only invariants are 15 single-window sums that are identically 0 on particular arcs: two piercings that always cancel. These are trivial.

Prediction "no combination containing Q_N is invariant" (65 %): MET, and stronger than predicted.

## Reading
- The column excess in the crossing window is **not** paid by an identity with the other windows of the same great circle, at least not linearly in these window sums. For an open path the window sums vary independently with h; a closed-curve linking identity would need the closing arcs through the pole and the shared arc j, which this setting does not provide.
- With P409 (no fixed local budget works) this closes both of Fable's P409 options except (b), the edge-rule route. P410 supports that route on every path solved so far.
