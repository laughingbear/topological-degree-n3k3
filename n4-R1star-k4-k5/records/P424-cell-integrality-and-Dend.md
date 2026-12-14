# P424 — two tests from Duet's proof-targets literature check: single-cell integrality (fails at 6-cells) and (D-end) with explicit end rules on all hard N = 10 chirotopes (holds at both ends) (2026-12-12, 22:10–22:36 PT, Opus 5.5) — UNREVIEWED

- Source of the ideas: `claude/results/topdeg-proof-targets-litcheck-2026-12-13.md`, which suggested (i) checking whether the per-cell constraints are totally unimodular and (ii) choosing the (D-end) end explicitly from the crossing table, in the style of the zone theorem.
- Prereg `math-lab/g1arch/prereg11.txt`: P424 at 22:10 and NOTE 1 at 22:13. NOTE 1 moved P424b to run beside P423, before any P424b result. P424a RESULT at 22:12, P424b RESULT at 22:35.
- Archives:
  - `math-lab/p424/p424a.tar.xz` (471161c4…eb06), containing `cell424.py` and `cell424.log`;
  - `math-lab/p424/p424b_code_logs.tar.xz` (a9bd7408…4068), extracted in `math-lab/p424/b/`, containing `dend424.py`, its logs and the per-chirotope JSONL.

## P424a — is a single cell's polytope integral?
C_m = {η ∈ [−1,1]^m : |η_p − η_q + η_r − η_s| ≤ 2 for all p < q < r < s}, where m is the cell length.

**Method.** Every objective c ∈ {−1,0,1}^m was tested for m = 4…8. On each, the exact dual bound was compared with the maximum over ±1 patterns with ≤ 2 sign changes. Lemma 1 was also rechecked exactly for these m.

**Results.**
- **m = 4, 5: integral.** The exact dual equals the integer maximum on every objective (80 and 242 objectives).
- **m = 6: not integral.** Exactly 2 of the 728 objectives have a fractional optimum: the alternating c = (−1,1,−1,1,−1,1) and its negative. The point (0,1,0,1,0,1) scores 3, while the best ±1 pattern scores 2; both values were checked exactly.
- **m = 7, 8: not integral either** (28 of 2,186 objectives and 202 of 6,560).
- m = 9…12 were not run. The launching kernel closed after 60 s, and those lengths do not occur anyway (next point).
- **Which cell lengths occur:** in 20,000 random 6-vector configurations, the number of positive 4-subsets was 0, 3, 4, 5 or 6. That is evidence that m ≤ 6, not a proof.
- Prediction "C_m integral" (60 %) FAILED.

**Reading.** All fractional optima of Q must come from two sources:
1. 6-member cells whose objective alternates around the cycle (in the setting of Q: a 6-member cell with all six members crossing and ι alternating);
2. interactions between cells.

So total unimodularity cannot explain integral LP values. Any fractional part of a (P_gen) dual has to live in 6-cells or in chains of cells.

## P424b — (D-end) on every hard N = 10 chirotope, with end rules
**Set.** All 28,649 chirotopes on the 793 hard tables at N = 10 (n = 9, B(9) = 16). The tables were regenerated on the PC by `t423p1.py 10`, and the count matches P421 and P422.

**Computed for each chirotope.** Float LP values (HiGHS) of the LP maximum Φ_LP for:
- the chirotope γ itself;
- the left minor γ minus vertices {0, 1};
- the right minor γ minus vertices {8, 9}.

The left and right differences are dL = Φ_LP(γ) − Φ_LP(left minor) and dR = Φ_LP(γ) − Φ_LP(right minor). (D-end) needs min(dL, dR) ≤ n − 2 = 7.

**Rules compared.**
- **R_small:** remove the end with fewer crossing pairs through its two end arcs.
- **R_outer:** remove the end whose crossing pairs reach less far into the path.
- **R_left:** always remove the left end.

**Results.**
- **(D-end) failures: 0.** **Both** ends satisfy the bound on every one of the 28,649.
- min(dL, dR) ranges from 3 to 19/3. Its histogram: 3:1,016; 4:7,092; 14/3:2,831; 5:5,962; 6:10,359; 19/3:121; other values are rare.
- 2,076 chirotopes have zero margin at one end (dL or dR = 7).
- All three rules pick a working end everywhere. This is trivial here, because both ends work.
- Predictions: (D-end) holds on all (70 %) MET; R_small works on all (40 %) MET; R_left fails somewhere (85 %) FAILED.

**Reading.**
- On the hard tables the end choice does not matter, so this set cannot tell the rules apart.
- Fable found both-ends (D-end) failing at N = 7 and 8 (P421 PH6). Those failures must therefore lie on tables that are certified by blocks.
- A useful rule test needs chirotopes from block-certified tables with U > B(n), for example all N = 9 chirotopes with U ≥ 13, by SAT.
- This is evidence only. The float LP values are not certified, but no value lies near the threshold except the exact zero-margin ones.
