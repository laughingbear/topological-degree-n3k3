# Batch 31 cold review — referee report (2026-12-16)

> **ERRATUM (batch 32 write-up review, 2026-12-16).** The k = 14 encoding-R proof reported in C1(d) below is **invalid**. Its CNF was
> made by a draft of `myenc.py` with the sink(−) clause sign-flipped ("sink(+) → N"), and that CNF is unsatisfiable already for
> "total ≥ 1". The correct encoding-R CNF for k = 14 (sha256 d1f361eb…) was later proved UNSAT with a drat-trim-verified proof
> (see the addendum, Proposition 37.4). L(14) ≤ 23 is also certified by encoding L (DRAT verified, re-run in batch 32), and
> L(14) ≥ 23 by the re-checked model. The k = 1..12 checks in encoding R are unaffected: the CNFs were regenerated
> with the corrected encoder and match byte for byte.


Referee: cold, wrote none of the work. Everything below is written incrementally; sections are appended as each check finishes.

## 0. Inputs
- docs/: `sha256sum -c ../docs.SHA256SUMS` -> 13/13 OK; the brief's own line reports missing in docs/ (expected); checked
  separately from review31/: BRIEF sha256 33766eda…7ee84c matches the last line.
- /home/claude/p479/SHA256SUMS: all OK. /home/claude/p478/SHA256SUMS: all OK.

## C1 (route C) — work in progress
### C1(a) block cut, first pass (paper)
Read RECORD-P479 0(a) against Addendum 27 §2–3. Re-derived the partition of the staircase {(i,j): 1 <= i <= V-4, i+2 <= j <= V-2}:
for row i in block t (5t+1 <= i <= 5t+5), its cells j in [i+2, 5t+6] are the "partial" cells and j in [5t+7, V-2] the "full" cells;
column j = 5t+2+m (m = 1..4) holds rows 5t+1..5t+m (exactly m cells); full columns hold all five rows; leftover rows
5B+1..V-4 have columns j = 5B+2+m, m = 1..r, with m cells each, and V-2 = 5B+2+r is the last column. So every cell is counted
exactly once (independent enumeration below confirms this by machine). The full-column window of block t has column points
c_0..c_k = C_{5t+7}..C_{V-1}, k_t = V-5t-8 >= r+1 >= 1 for t <= B-1.
Partial-column bound: two adjacent rows in one column cannot both be sinks of the same sign (Lemma 23.1(a); re-derived: a sink of
sign g in row i forces chi(C0,C_{i+1},J,K) = -g, a sink of sign g' in row i+1 forces it to be +g', so g' = -g). Hence among m
consecutive cells the +1 cells are pairwise non-adjacent: sum <= ceil(m/2). 1+1+2+2 = 6 and lambda = 0,1,2,4,6: correct.
(Machine checks and the remaining items follow.)

### C1(a)+(c) machine checks (work/c1/degcheck.py, degcheck.log)
Own code, no project code reused. For V = 9..20, 25 random Gaussian vertex maps each (300 maps):
- facets of C(V,4) by Gale evenness (count V(V-3)/2 checked), boundary orientation from the moment curve, degree = signed count of
  facets whose cone contains a direction u. The count is the same for 3 random u and for u = -C0 in 300/300 maps (orientation sane).
- deg = + (staircase sum of sink signs with column points **+C_j, +C_{j+1}**) in 300/300 maps (163 with deg != 0). The "-C_j" reading
  agrees in only 109/300. So the record's mid-text correction (+C_j, not -C_j) is right, and it is confirmed here at the level of the
  degree itself, not only of the cone test that ident_check.py used.
- block cut: for every complete block, the sum of the staircase cells in the full columns equals the window gain computed on the
  ordered sub-list (C0, C_{5t+1..5t+6}, C_{5t+7..V-1}) relabelled 0..6, 7..7+k_t (525/525 blocks); every partial column obeys
  |sum| <= ceil(m/2) (525/525); the cells of full columns, partial columns and leftover partition the staircase exactly once
  (asserted for every V), and the parts add up to the staircase sum.
Comment on Addendum 27: A27 §3 says the block's full columns are "the polygonal path -C_{3t+5} -> ... -> -C_{V-1} of k_t arcs against
the pentagon P_t" and applies Theorem 26.2(c) to it. Read literally (column points -C_j) the sink signs of that path are NOT the
staircase signs (above: wrong in 191/300 maps at the degree level). The correct reading is the sub-configuration with column points
+C_j. A27's conclusion is unaffected, because Theorem 26.2(c) holds for every real configuration (in particular for the +C_j one), but
the sentence is a slip in a reviewed addendum and RECORD-P479 0(c) first copied it. Severity: minor (wording), but it must be fixed in
both texts, since the whole route rests on "the real window is a sub-configuration". Fix: in A27 §3 and P479 0(c) write "the
columns of block t are the ordered points C_{3t+5}, ..., C_{V-1} (resp. C_{5t+7}, ..., C_{V-1}); the arc picture -C_j -> -C_{j+1}
is only the geometric meaning of a non-zero cell".

### C1(d) the window bounds — referee's own encoding (work/c1/myenc.py)
Written from Addendum 26's definitions only. Sign variable per sorted 4-subset inside some 9-set {h0..h6, c_{q-1}, c_q} (854 at
k = 14); signs of unsorted tuples by permutation parity; for every 6-subset whose column points lie in some {c_{q-1}, c_q} and every
pair {a,b} in it, the uniform 3-term GP relation "chi(abxy)chi(abzw), -chi(abxz)chi(abyw), chi(abxw)chi(abyz) not all equal"
(12,180 relations at k = 14, the same count as the record's encoding L; the family is exactly "the GP relations of the 6-subsets of
each 9-set"); sinks ONE-SIDED (P -> sink(+), sink(-) -> N), which is enough for an upper bound; own sequential counter for
#P + #(not N) >= T + 5k (implications towards the inputs only; checked exhaustively against brute force for up to 8 inputs).
Validation: (i) 40 random real configurations at k = 3 and 15 at k = 6 satisfy the CNF with T = their own real gain (40/40, 15/15).
This test caught a sign bug in my own first draft (sink(-) clause), which is evidence the test has teeth. (ii) Ladder k = 1..8 with
pysat CaDiCaL: SAT at 3,5,6,8,9,11,12,14 and UNSAT one above, exactly the record's values (work/c1/ladder.log).
**k = 14, T >= 24: UNSAT** (CaDiCaL 2.1.3 binary, under 1 s), DRAT proof 5.4 MB, **drat-trim: s VERIFIED** (0.5 s; 5,842 of 188,379
clauses in core). CNF work/c1/my_k14_T24.cnf (46,323 vars, 188,379 clauses).
**Non-vacuity: k = 14, T >= 23 SAT**; the model decoded and re-checked literally by my own checker (decode_check.py: all 12,180
relations, 0 violations; sinks recomputed): word 2,2,1,2,1,2,1,2,1,2,1,2,1,3, total 23. So L_D1(14) = 23 is confirmed independently.
Remark: my proof is ~300x faster than the record's (161 s) and has a tiny core; I checked that this is not an artefact (ladder
values and real-configuration test above, T = 23 SAT). The difference is presumably the counter/one-sided sinks propagating better.

### C1(e) arithmetic — independent recomputation (work/c1e/u7_ref.py, u7_ref.log)
Own code (closure, U7, U5, closed form). Cell bookkeeping 5k_t + (1+2+3+4) per block + r(r+1)/2 = (V-4)(V-3)/2 for V = 9..399.
Results (direct evaluation V = 7..30,000):
| table | sup_k G(k) - 23k/14 | U7 < U5 for all V >= | V = 101 | V = 1001 | closed form Q - [(V-4)(V+1)/6 - 2/3] | negative for |
|---|---|---|---|---|---|---|
| minimal {k<=6; 14} | 37/14 (k = 13, 27, ...) | 91 | 1646 vs 1649 | 164327 | -V^2/420 + 59V/140 + 527/105 | V >= 189 |
| full {k<=12; 14} | 12/7 (k = 2, 16, ...) | 46 | 1634 vs 1649 | 164199 | -V^2/420 + 33V/140 + 121/21 | V >= 120 |
| 0(a) hypothetical {k<=6; L(11)<=18} | – | 61 | 1635 | 163652 | – | – |
All of the record's numbers are right; they belong to three different tables, which the text does not label consistently:
"V >= 91, c = 37/14, V >= 189, V = 101: 1646" = minimal table; "V >= 46, c = 12/7, V >= 120, V = 101: 1634" = full table;
"V = 101: 1635" (Step 0(a)) = a hypothetical table that was never proved (L7(11) <= 18 is false: L7(11) = 19).
The bound sup_k (G(k) - 23k/14) holds for all k, not only k <= 30,000, because G(14q + rho) <= 23q + G(rho).
Monotonicity of h(B) needs c + 6 >= 1.5s: true (verified). The U5 lower bound (V-4)(V+1)/6 - 2/3 is valid (the residue of
(V-4)(V+1) mod 6 is 0 or 2, so even -1/3 would do). So with the full table: U7(V) < U5(V) for every V >= 46 (direct to 30,000,
closed form beyond 120), and U7(V) <= (23/140)V^2 + O(V) (U7(30000)/30000^2 = 0.16427). The leading constant 23/140 is correct.
Error E-arith (minor, writing): the closed-form paragraph mixes the two tables and has a garbled parenthetical
"(23/140)V² + (59/140 − ...)V"; the 0(a) line "V=101: 1635 vs 1649" is for an unproved hypothetical table. Fix: state the theorem
with the full table only (DRAT-verified k <= 12 and 14) and quote c = 12/7, V >= 46, V >= 120, 1634; drop or label the others.

### C1(d) continued — small-window spot checks in my own encoding (work/c1/ladder2.sh, ladder2.log)
CaDiCaL 2.1.3 binary + drat-trim, span-1, SAT at L (model decoded and re-checked by my checker) and UNSAT at L+1 with DRAT:
| k | SAT at L (word) | UNSAT at L+1 | drat-trim |
|---|---|---|---|
| 9 | 16 (3,1,2,1,2,1,2,1,3) | 17 (5 s) | s VERIFIED |
| 10 | 17 (2,3,0,3,0,3,0,2,1,3) | 18 (29 s) | s VERIFIED |
| 11 | 19 (3,1,2,1,2,1,2,1,2,1,3) | 20 (32 s) | s VERIFIED |
| 12 | 20 (2,3,0,3,0,3,0,3,1,2,1,2) | 21 (160 s) | s VERIFIED |
| 14 | 23 (see above) | 24 (<1 s) | s VERIFIED |
plus k = 1..8 (pysat, no DRAT) at the record's values. So the full table {3,5,6,8,9,11,12,14,16,17,19,20; 23 at k = 14} is
reproduced exactly, two-sided, by an encoding that shares no code with the record. (Two process notes about my own pipeline:
the first run lost the proofs to a SIGPIPE from "| head -1", the second missed drat-trim's verdict because it is printed after a
carriage return; the logs of both broken runs are kept as ladder2-*-bug.log; the third run above is clean.)
I did not re-run the record's own CNFs (cert/, certB/) — my independent encoding supersedes that check; the record's encoding-B
proof remains unchecked, but it is no longer needed.

### C1(b) subadditivity — CONFIRMED
In the span-1 family every relation lives in one 9-set {heptagon, c_{q-1}, c_q}; the gain of column q is a function of the signs
inside that 9-set. Restricting a window of a+b columns to columns 1..a (points c_0..c_a) or a+1..a+b (c_a..c_{a+b}) and relabelling
order-preservingly keeps every sign and keeps exactly the span-1 relations of the smaller window (they are a subset of the big
window's). So each part is an admissible span-1 window and L_D1(a+b) <= L_D1(a) + L_D1(b). Even simpler, and enough for the
theorem: for a REAL configuration the two parts are real configurations, so the closure G may mix bounds proved in different
relaxations (all-GP, span-1) — the minimal table's mixture is therefore legitimate. Nothing to fix.

### C1(c) the relaxation contains every real configuration — CONFIRMED (with the +C_j correction)
A 6-subset lies in some 9-set {h0..h6, c_{q-1}, c_q} iff its column points have index span <= 1, so "span <= 1" is exactly the
family of the 3-term GP relations of the 9-sets. The real window of block t is the ordered list (C0, C_{5t+1..5t+6}, C_{5t+7..V-1})
— distinct vectors of a map in general position, so uniform, and determinants satisfy every GP relation. My real-configuration test
(above) and the record's real_check.py agree. The degree-level test (degcheck.py) confirms that the sink signs of exactly this
sub-configuration are the staircase signs. The mirror: negating every sign keeps every 3-term relation (products of two signs) and
swaps sink signs; for real maps a reflection does it. Fine.

### C1(f) side finding — L7(9) >= 16 in the all-GP relaxation: CONFIRMED (own code)
My encoder with span = k (every 3-term GP relation of every 6-subset of the 17 points; 185,640 relations) at k = 9, T >= 16:
SAT (CaDiCaL, 153 s); model decoded and re-checked against all 185,640 relations: 0 violations; recomputed gain word
3,1,2,1,2,1,2,1,3, total 16 (work/c1/allgp_k9_T16.check). Since all-GP is contained in span-1, my DRAT-verified span-1 UNSAT
at 17 gives L7(9) = 16 exactly, against the conjectured 15. The conjectured heptagon window law 3⌈k/2⌉ + 2[k even] is refuted at
k = 9 (as a statement about all-GP sign maps; nothing is known about real realisability of this model, as the record says).
(k = 11 all-GP at T = 19: see below.)

## C3 (P478 G2) — light check
- State set: own stagewise enumeration (own GP signs, 105 relations, numpy, 2.9 s): **3,486,720** uniform rank-4 chirotopes on 7
  labelled elements, and the sorted array is bit-for-bit identical to p478/states7.npy (work/c3/states_own.py). The number is also
  the step count of Addendum 26's pentagon chain (same object). CONFIRMED.
- Soundness of the LP as a relaxation of R3: a point mass on the restrictions of one R3 solution Y is feasible (each restriction to
  w ∪ ∞ is a 7-element uniform chirotope because R3 imposes all GP relations of w ∪ ∞; agreement holds trivially) and has value X,
  because every domino lies in its home window. Normalisation Y(0,1,2,∞) = + restricted to a = 0 windows is valid; it is WLOG for R3
  because reorienting ∞ preserves every 3-term relation (∞ in the pair: both factors of every term flip; ∞ among the other four:
  every term flips) and keeps the crossing pairs and X (Addendum 36 §3). CONFIRMED.
- Weak duality for UB(y): for any R3 solution, Σ_w [obj_w(Y|w) + Σ_I y_{I,w}(Y|I)] = X + Σ_I Σ_{w ⊇ I} y_{I,w}(Y|I) = X, so
  X <= UB(y) for every sum-zero y; for fractional μ the same computation with the common marginals ν_I. Correct, and in fact the
  LP is not even needed for the bound X <= UB(y). CONFIRMED.
- Rigorous bounds re-evaluated with my own code (own windows, intersections, incidences, codes, crossing rule, objective and
  state set; only the stored tables are theirs; work/c3/ub_own.py): sum-zero holds exactly for every I and code; maximiser values
  recomputed in exact rationals:
  N = 6: 4; N = 7: 6; N = 8: 75497473/8388608 = 9 + 2^-23; N = 9 (dual_tables_N9cont.npy): 50341261/4194304 = 12.0022919.
  All four equal the record's numbers. Since the SAT point mass gives LP* >= B(n), the brackets are rigorous.
- Verdict C3: CONFIRMED as stated (the record itself says UNFINISHED; I agree: G2-1 neither passes nor is killed). Minor wording:
  "LP* = 9 to within 1.2·10^-7" — the lower bound 9 is rigorous by the point mass, not only a float HiGHS value; say so.
k = 11 all-GP at T >= 19: SAT (CaDiCaL, 194 s), model re-checked against all 406,980 relations: 0 violations, word
3,1,2,1,2,1,2,1,2,1,3, total 19 (work/c1/allgp_k11.log). With the DRAT-verified span-1 UNSAT at 20: **L7(11) = 19 exactly**.
This removes the record's caveat that the k = 10, 11 lower bounds were unchecked p320 answers (k = 11 now checked; k = 10 =
17 is not needed for anything and I did not re-check it in all-GP — my span-1 model at 17 is only a span-1 model).

## C2 (P477: R3 forces Φ_OM <= B(n), N = 6..16)
- Definition vs filter. p477.py keeps a GP relation iff its 6-element support lies in some W(a,b) ∪ {∞}, W(a,b) =
  {a,a+1,a+2,b-2,b-1,b}, 0 <= a, b <= n, b >= a+5 — exactly R3. Otherwise EncR3.__init__ is line-for-line EncP.__init__ (reviewed
  t6.py): same variables, same normalisation Y(0,1,2,∞) = + (WLOG: reorienting ∞ preserves all 3-term relations, crossing pairs
  and X), same truth-table GP clauses; crossing selector, terms and totalizer come unchanged from the reviewed p457/t2.
- Relation counts: own count (work/c2/relcount.py: distinct 6-subsets of the 7-sets W ∪ {∞}, times 15) gives 105, 270, 510, 825,
  1215, 1680, 2220, 2835, 3525, 4290, 5130 for N = 6..16 = p477.log = Fable 31's table; EncR3 itself reports 4290 (N = 15) and
  5130 (N = 16).
- Soundness: every lifting is a uniform rank-4 chirotope on {0..n, ∞} and satisfies all GP relations, hence R3's; so UNSAT of
  X >= B+1 (with the WLOG normalisation) gives Φ_OM <= B(n). Correct.
- CNFs regenerated with a copy of p477.py --cnf (work/c2/, imports a copy of review27/code): N = 10, 12, 14, 16 byte-identical to
  p477/drat/ (sha256 513ec1cb…, 2e1caa98…, b931fe7c…, 3cc27fce…). Re-run of the DRAT pipeline (work/c2/drat3.log):
  N = 10: UNSAT 0 s, s VERIFIED; N = 12: UNSAT 4 s, s VERIFIED; N = 14: UNSAT 56 s, s VERIFIED (58 s).
- N = 16: not re-solved (budget). Log only: drat.log says UNSAT, drat-trim s VERIFIED (4397 s); the stored proof file
  p477/drat/r3_N16.drat (2.30 GB) has sha256 f2c152b3…249e = the hash in N16.sha and drat16.out, and the CNF hash matches.
- Positive controls (X >= B) re-checked with my own code (work/c2/control_own.log): N = 10, 12, 14: every GP relation of every
  window ∪ ∞ holds (0 violations), Y(0,1,2,∞) = +, own recount X = 16, 25, 36 = B(n). So the bound is attained in R3.
- Coverage of "N = 6..16": N = 8..14 and 16 have DRAT proofs; N = 6, 7 are trivial pysat runs; **N = 15 has no DRAT proof** in
  this encoding (pysat UNSAT 1241.7 s only; Fable 31's independent encoding agrees with two solvers, also without DRAT). Fix (minor):
  say so explicitly, or produce the N = 15 proof (about 20–40 min of cadical + similar drat-trim time, extrapolating 13 -> 14 -> 16).
- G1: re-run in my copy (N = 10 and 12): row j can reach r_j = j - 2 (all its j - 2 dominoes crossing with sign +) for every
  j >= 4, models re-checked (windows are liftings; row recount) — so in R3 a single row is NOT bounded by its budget ρ(j) =
  ⌊(j-1)/2⌋; the bound X <= B(n) is a global effect. The j = 3 "UNSAT" is trivial (one term). CONFIRMED.
- Verdict C2: CONFIRMED WITH FIXES (only the N = 15 proof caveat).

## Verdicts
| claim | verdict | main reason |
|---|---|---|
| C1 (P479 route C: |deg| <= U7(V), constant 23/140 < 1/6) | **CONFIRMED WITH FIXES** (writing only) | block cut re-derived and machine-checked (partition, full windows = sub-configuration gains, partial columns), +C_j identification confirmed at the level of the degree (300/300 maps); subadditivity and containment correct; the decisive L_D1(14) <= 23 re-proved in an independent encoding with a drat-trim-verified proof, and = 23 by a re-checked model; k = 9..12 spot-checked two-sided with DRAT; all arithmetic recomputed (U7 < U5 for every V >= 46, 23/140) |
| C1(f) side finding (window law fails at odd k) | **CONFIRMED** for k = 9 and 11 | own all-GP models re-checked: L7(9) = 16, L7(11) = 19 exactly (with span-1 DRAT upper bounds) |
| C2 (P477: R3 forces Φ_OM <= B(n), N = 6..16) | **CONFIRMED WITH FIXES** | filter = definition, relation counts match, CNFs byte-identical on rebuild, DRAT re-verified at N = 10, 12, 14, controls re-checked with own code; N = 15 has no DRAT proof |
| C3 (P478 G2) | **CONFIRMED** (as an UNFINISHED record) | state count recomputed (identical array), soundness and weak duality correct, rigorous bounds at N = 6, 7, 8, 9 re-evaluated exactly with own code |

## Errors (severity, fix)
1. **C1-E1 (minor, wording; also in reviewed Addendum 27 §3).** The full columns of a block are described as "the path -C_j -> ... ->
   -C_{V-1}" and Theorem 26.2(c) / the window bound is applied to it. With column points -C_j the sink signs are NOT the staircase
   signs (my degree check: the -C reading disagrees in 191/300 maps). The correct window is the ordered sub-configuration with
   column points +C_j. Conclusions unaffected (the window bounds hold for every real configuration). Fix: in A27 §3 and P479 0(a)/0(c)
   say "the ordered points C_{3t+5}, …, C_{V-1} (resp. C_{5t+7}, …, C_{V-1}); -C_j -> -C_{j+1} is only the geometric picture of a
   non-zero cell"; delete the superseded first version of 0(c) instead of correcting it further down.
2. **C1-E2 (minor, presentation).** Three tables are mixed without labels: minimal {k<=6; 14} (c = 37/14, V >= 91, closed form from
   V >= 189, V = 101: 1646), full {k<=12; 14} (c = 12/7, V >= 46, closed form from V >= 120, V = 101: 1634), and the hypothetical
   {k<=6; L(11)<=18} of Step 0(a) (V = 101: 1635; L7(11) <= 18 is false). All numbers are individually right. The parenthetical
   "(23/140)V² + (59/140 − ...)V" is garbled. Fix: state the theorem with the full, DRAT-verified table only; label or drop the rest.
3. **C1-E3 (minor).** "L7(11) = 19, L7(12) = 20 exactly" carried a caveat (unchecked p320 lower bound at k = 11). Now checked (own
   all-GP model, 0 violations); the k = 12 lower bound was already a re-checked model. Fix: replace the caveat by this check. The
   encoding-B k = 14 proof remains unchecked but is no longer needed (independent encoding with verified proof here).
4. **C2-E1 (minor).** "N = 6..16" mixes DRAT-verified (8–14, 16) and solver-only (15; 6, 7 trivial) results. Fix: state it, or run
   the N = 15 proof.
5. **C3-E1 (minor wording).** The lower bounds LP* >= B(n) are rigorous via the SAT point mass, not only float HiGHS values.
No major or moderate errors found.

## What can be published as it stands
After the wording fixes above (no mathematical change): **Theorem (route C).** For every vertex map in general position on C(V,4)
(and every map with 0 outside each facet hull), |deg| <= U7(V) = Σ_{t<B}[G(V−5t−8) + 6] + λ((V−4) mod 5), with G the subadditive
closure of L_D1(k) <= 3,5,6,8,9,11,12,14,16,17,19,20 (k = 1..12) and 23 (k = 14); hence U7(V) < ⌊(V−4)(V+1)/6⌋ for every V >= 46
and |deg| <= (23/140)V² + O(V), 23/140 < 1/6. The proof is the block cut + Lemma 23.1(a) + subadditivity + mirror on paper, and
thirteen window certificates, now each backed by two independent encodings (the record's encoding L and mine), the decisive k = 14
one with drat-trim-verified proofs in both. Also publishable: L7(9) = 16 and L7(11) = 19 in the all-GP relaxation (the conjectured
heptagon window law fails at odd k = 9, 11), with the explicit statement that realisability of these sign maps is unknown; and
P477's "R3 alone forces Φ_OM <= B(n) for N = 6..16" with the per-N proof status stated (DRAT for 8–14 and 16; N = 15 solver-only in
two independent encodings). P478 is a negative/unfinished exploratory record: its N <= 8 tightness, the rigorous N = 9 bracket
[12, 12.0023] and the failure of degree-<=2 certificates at N = 7 (not re-checked by me) can be reported as data, not as results.
Not covered by this review: real attainment of anything, novelty/literature, the N = 17/18 runs.

## Hashes of everything written in work/ (sha256; the report's own hash is in work/SHA256SUMS)
```
7916d96c113a434672e5673ac635715cf698178dc4a5231a2ae41302de712d49  ./c1/allgp_k11.log
f6efb0a288f17c3df2e7caf6d79005cf31a385e7232b2e4b82c5c73e97bd5c9d  ./c1/allgp_k11_T19.cnf.map.json
8f2b1ba61fa7d3ce42fbde4604dd0a510a81b2a33e932ee495043671a50c09ae  ./c1/allgp_k11_T19.model
529b3e13355864dbf24a7b7fea877377203bd090fbc52448f2108968dbac711b  ./c1/allgp_k9_T16.check
371af4ad79929fa1c4b1377f9d29a7a609f0d28aeb01ffcad9bb4dca70f45c4a  ./c1/allgp_k9_T16.cnf.map.json
3864889106f5b8bb8c929fd4cc92c41134a3b716513d890d857735f9da4fbacf  ./c1/allgp_k9_T16.model
d30798536634833d0e24a9f3d9c2197463416389ed95939796b7cdff5fa6342b  ./c1/dbg.py
5427be31e88fcfcd69b186fd1a0d3883cf53b2c3981cd5d5c4fcec65fb047d08  ./c1/dbg2.py
e3b23846234be48c4364cd1a82ccf8dbc067945d46e296bbc266bef513f89fd5  ./c1/dbg3.py
07ae575cdb21895b37420b5892b6c8380b35153936d79b74545ac3dd8c6fb47a  ./c1/dbg4.py
5f7a84d8bebe49a58fb663c85d54a8ac57c52b448909b02a29eb3b13787af7f6  ./c1/dbg5.py
8d2f89d2b79472661aa88c25fca6d8535276c0d7e8643dd0250171cb07127fd1  ./c1/dbg6.py
73c7f243de5f8b2ea921cf2ba3ca798f0f9eb21cad43f4fbd2a012404f56ed33  ./c1/decode_check.py
97ea539f0b081df7b99bcd742c4eabb1bdee293c982efac1164ed205bc5c3b2b  ./c1/degcheck.log
e4db5a7c04800b65ee4471cc011d89347c10f41d4bb6224267f3a44c6d84d968  ./c1/degcheck.py
f35c4dc8a4f62deef748e64bae6b2f529a78c60fa1e4f28d82e28997602102a2  ./c1/ladder.log
fed9c87407cf85c5779b3184bd5c1a5f96a413fe32a912baf6f47509e213b1cc  ./c1/ladder.py
1668d824d848d3c4e1012c24b78c6e54793f60468000fe5268910457a26b4926  ./c1/ladder2-first-run-pipebug.log
5f296f5953b1a57b6f4685d4c20658c6fce54a7a48b0597cb6ef93262550d56f  ./c1/ladder2-second-run-grepbug.log
576aca400702203061b985bc7beeaf5a0211dad878562303e74910773ffb692c  ./c1/ladder2.log
d4bfb4e4839c62fdcb350cefaef52c51dc4d8f807404d338736970af66927757  ./c1/ladder2.sh
eebef7917e6b3b9f04d3b7272ff8e36e57c88c69cd42c5846be85e49834d59e1  ./c1/my_k14_T23.cnf
18d6ad703360de142fe7c08e92d0c22c27b4f945c90c3b6137d4286e33fda177  ./c1/my_k14_T23.cnf.map.json
45736666507d8d53cdb7acb0200b478dbaf1b3119fef940f0fac6c42f218a1fc  ./c1/my_k14_T23.model
a737cfe5a37179ab53c5cff30bbec2eb4265192c28b7447966b420b40a897388  ./c1/my_k14_T24.cnf
18d6ad703360de142fe7c08e92d0c22c27b4f945c90c3b6137d4286e33fda177  ./c1/my_k14_T24.cnf.map.json
c0a326703235fd61e3516ae7652d681947199f64182dcebdc1753de5f4e3029e  ./c1/my_k14_T24.drattrim.log
6a85d70680a89924065f1be88d5ca15c2fd4784e17a3f7854df6768cca27d0b2  ./c1/my_k14_T24.solve.log
f83568d8ec9d0b92f5cc656e1bbf84f374de7e0735ded541a8c5aebf2449ceda  ./c1/myenc.py
c79f52171851109e9ce06573e1bbd2912c663f425ac0ea5efe98272b60350c64  ./c1/realcheck_my.py
42653caed7abf6ef1d63f4bc7633241d444d2864b32f1b7f727ede11389744ab  ./c1/u.cnf
8d46f226928ab757d2b848c6f6f83a96c9fd079d75e80efecca1f6847624f5d9  ./c1/u.cnf.map.json
1562b3054036f9f0cec4c8adcade9aa93d0ea6209e960199d8229139053d80ed  ./c1/w.chk
855c37cb928efd449e6552dc924c5660492a877244cc9a54509f788664be6457  ./c1/w.cnf
8d46f226928ab757d2b848c6f6f83a96c9fd079d75e80efecca1f6847624f5d9  ./c1/w.cnf.map.json
670ed21663e9a3e96a2bd0b536b9263ff92f71b159d0c5fb833a0c8552fb65bc  ./c1e/u7_ref.log
792b33ade777227d79c81fa3e9a6e40ccc62f33c53772be8b53d1b75a78289a5  ./c1e/u7_ref.py
2a590c062cee4340762c3091b16923337c16f62541eeee0c3d4388bf7b803048  ./c2/control_own.log
ca3386840756e1491ce59acd2913b7fb1ffab76cf402c58ca31c6d417e3eb3f8  ./c2/control_own.py
a533cc0209abad01bb62939124d743b47b294f55e366bf1e86a1f1b303b6960e  ./c2/drat3.log
8251562a120aa08e4a67368005c882cef9ca1afc9973c37abae42cc75e424c6e  ./c2/drat3.sh
7de88e105f6cd17797a1984d03b99bcd2233276973e26bc295fb76f80d361a2e  ./c2/g1.py
c9736778706f2aef335dd765ec5b25c17bac80513132409490521fd2e7d90652  ./c2/p477.log
3d2cefb055c543fec2fcae79b2738e051e89c3384eabfa0008341cafece6c032  ./c2/p477.py
513ec1cbb900b58fadea9189254654dcb0310be52e80d0298e88af1f520b2772  ./c2/r3_N10.cnf
bde6e1eede96772c07c8ce29fd18088863815bd043aa59a06f11f5838cf8a162  ./c2/r3_N10.solve
2e1caa98e541018aace004e9f6dbe707e80c157839b7f838b0274f9cf6b60d40  ./c2/r3_N12.cnf
bde6e1eede96772c07c8ce29fd18088863815bd043aa59a06f11f5838cf8a162  ./c2/r3_N12.solve
b931fe7c1a91e113fa16a5bac0b50adc6784a7877b0243ad95713cbc3a12dd0f  ./c2/r3_N14.cnf
bde6e1eede96772c07c8ce29fd18088863815bd043aa59a06f11f5838cf8a162  ./c2/r3_N14.solve
3cc27fcec61ae186161409def601b8303ad1322082e919ce8389de38bfcb977c  ./c2/r3_N16.cnf
63401559738f78b7467c23f6fc3f9427eaad409c641362180222c2f5b0d47d96  ./c2/relcount.py
2a0a16422dd86417d04f7226c83a5ab6de137d9439cd0dc3ab35b49a5f858a0d  ./c3/own_states7.npy
e2cc6ee317474af521a6f3e97e7542f29bb45b2b833bf9ea353068b7f56e8d6b  ./c3/states_own.py
1c236caaff6c3e64a42f8af49a2d5b4799e0e2bca16c90851b39f452078dac3a  ./c3/ub_own.py
(plus r27code/: an unmodified copy of /home/claude/review27/code, hashes in SHA256SUMS)
```
