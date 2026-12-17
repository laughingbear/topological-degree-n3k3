# REPORT — batch 42 cold review of P496 (Plan A: heptagon span-1 window rate 3/2) — 2026-12-17

Referee: cloud subagent, no prior exposure. Inputs `/home/claude/review42/docs` (`sha256sum -c ../docs.SHA256SUMS`: all OK at
start and at end). Work in `/home/claude/review42/work` (scripts `scripts/`, logs `logs/`). Tools built by me from GitHub:
CaDiCaL rel-2.1.3 (`f13d7443`), drat-trim (`2e3b2dc`) — the shipped binaries in `p496work/tools/` were NOT used. The server
restarted twice during the review; every interrupted run was resumed from its own output files (one checker chunk was re-run).

## Verdict table

| Item | Verdict |
|---|---|
| **C1 Soundness argument** | **CONFIRMED** (constant exactly +5 = recorded max φ; free start, first/last columns and fixed heptagon all correct) |
| **C2 Encoder and checker, line by line** | **CONFIRMED** (no error; checker shares col9.py with the search, so an independent encoder was built — C3(b)) |
| **C3(a) re-run of verify_leaves.py on both 3/2 files** | **CONFIRMED**: 691/691 + 249/249 batches UNSAT + `s VERIFIED`, partitions OK, max φ = 5 |
| **C3(b) independent encoder on 184 leaves** | **CONFIRMED**: 184/184 UNSAT + DRAT VERIFIED, incl. all 78 FS35 leaves and all 12 max-depth leaves; non-vacuity control on every leaf |
| **C3(c) rate.c exact chains vs certificate** | **CONFIRMED** on 3 heptagons (two FS35 leaves, one 3/2-cycle heptagon): 0 violating edges among 172,678,992 exact-chain edges, max exactly 0 |
| **C4(a) tampered leaves rejected** | **CONFIRMED** (7 kinds, both checkers) |
| **C4(b) below-3/2 control** | **CONFIRMED** (done here; was unfinished in the record): explicit 3/2 cycles ⇒ no certificate at 29/20 can exist for their cubes; checker rejects at 29/20; search returns WALK at 29/20 |
| **C5 Lemma S** | **CONFIRMED** (hand proof below; 127/127 window tests; negative control fails as it must) |
| **C6 Exact statement and constant** | **CONFIRMED WITH FIXES** (E4, E5: wording/closed form only). 2L(k) ≤ 3k+5 is exactly the input A37 needs; \|deg\| ≤ (3/20)V² + V/20 + 17/5 for all V ≥ 7; beats A37 (23/140) for every V ≥ 23 and Theorem 27.1 (1/6) for every V ≥ 25 |
| **C7 Other-half certificates (P496-B)** | sub-root (−22,+1): **CONFIRMED** (239/239 batches UNSAT + VERIFIED, exact partition, max φ 5, own encoder on 41 leaves). Sub-root (−22,−1): **PENDING** (still running on the PC at report time) |

**Overall: the claim 2·L(k) ≤ 3k + 5 for every k ≥ 1 (heptagon span-1 relaxation, free start) is CONFIRMED.** It rests on the
two + half files + Lemma S (proved by hand here), and three quarters of it now also has a direct certificate without Lemma S.
No critical or moderate error was found. Findings E1–E7 are minor / wording.

## Separation: what I computed vs. what I read

*Own computation:* C3(a) re-run (project checker, unchanged, my solver builds); own encoder `my9.py` + validation (`test_my9.py`),
C3(b) on 184 + 41 leaves; own partition check (`partition_check.py`); rate.c (reviewed code + one dump line) on 3 heptagons and
edge check (`c3c_chain.py`); C4 cycle search (`find_cycle.py`), cycle tightness (`c4_cycles.py`), checker at 29/20 and 30/20,
search at 29/20 (`below_check.py`, project code), tamper tests (`c4_tamper.py`); Lemma S window tests (`lemmaS_test.py` +
control); U7 recomputation (`u7_new.py`); C7 re-run and checks. *Reading only:* the RECORD's §4 search description, tree.py
internals beyond the interface, the 8/5 and 14/9 certificates (not re-run; one 8/5 leaf per C3(c) heptagon was edge-checked).

## C1 — Soundness argument

Leaf condition (as encoded, C2): for every sign map on the 126 4-subsets of {0..6, J=7, K=8} satisfying all 1,260 3-term GP
relations of all 6-subsets, whose heptagon signs satisfy the cube: Q·gain − P + φ(cls J) − φ(cls K) ≤ 0, cls(c) = vector of
χ(sorted T ∪ {c}), T ∈ FS (the leaf's level), φ ≥ 0 integer, 0 on unlisted classes. This is exactly the requested statement:
in a span-1 window, column q restricted to {h₀..h₆, c_{q−1}, c_q} (relabelled in order; c_{q−1} < c_q) is such a 9-point map
(the window's relations on that 9-set are exactly all 6-subsets of it — ngon.py `allowed6`), with gain = the window's column
gain (same G, same in-place replacement by h₀). Any 9-point GP map is allowed (superset of window columns ⇒ sound).

- Heptagon fixed: all columns share the 35 signs χ(S), S ⊂ {h₀..h₆}; H lies in exactly one leaf of the exact partition (C3(a)).
  The FS and φ are those of that leaf for every column.
- Class consistency: c_q's class is a function of χ(T ∪ {c_q}) with T ⊂ heptagon and c_q > all heptagon labels, so it is the
  same whether c_q is K of column q or J of column q+1.
- Telescoping over q = 1..k: Q·G ≤ P·k + φ(c_k) − φ(c₀) ≤ P·k + (max φ − min φ) ≤ P·k + max φ, since φ ≥ 0. With max φ = 5 in
  every 3/2 file (pp, pm, and mp), **2·G ≤ 3k + 5**. Free start: c₀ and c_k are arbitrary; nothing special about the first or
  last column (each is an ordinary 9-point column). The constant is tight: 2L(9) − 27 = 5 = 2L(11) − 33.
- Joint signs (two column points) are per-column variables and never shared — the 9-point quantifier covers them.

## C2 — Encoder and checker, line by line

`col9.py`: 126 sign vars (lex), `lit` with permutation parity; GP: for each 6-subset and pair a<b, terms χ(abxy)χ(abzw),
−χ(abxz)χ(abyw), χ(abxw)χ(abyz) not all equal, 16 six-literal clauses per relation — correct (and identical in meaning to
ngon.py). `sink_lits`: G = (r, r+1, J, K), replacements in place by 0 — same as ngon.py/rate.c. `gain_of` correct.
`verify_leaves.py`:
- Sinks one-sided as in ngon.py (P → sink+, sink− → N), sequential counter with implications toward inputs only; `atl[v]` ⇒
  gain ≥ v − 5. Sound for "≥" and complete (a violating map extends to a model by setting P, N, y exactly).
- `add_leaf`: violation ⇔ ∃ v, t: φ(J) ≥ v, gain ≥ t, φ(K) ≤ u = v + Qt − P − 1 (⇒ value ≥ 1); conversely take v = φ(J),
  t = gain. u < 0 skipped (φ ≥ 0), u ≥ vmax unconstrained. m_c → J-class = c, a_v → OR m_c (φ ≥ v), b_u → K-class ∉ {φ > u}.
  All per-leaf variables are only implied by z; final clause OR(z) ⇒ SAT iff some leaf of the batch is violated. Correct.
- Empty φ: violation ⇔ gain ≥ 2 (u = 2t − 4 ≥ 0). Correct.
- Partition check: recursive split-tree check; requires distinct heptagon variables, common split variable, both branches
  non-empty, leaf at exact depth, root prefix. Correct; I re-did it independently (volume + pairwise disjointness, C3(a)).
- Batching: base clause list sliced per batch, top reset — correct. FSLIST is read from the header: any FS list gives a sound
  certificate (class only needs to be a function of the column point's state), so trusting the header is harmless (E2).
- Shared code: the checker imports col9 (sign table, GP clauses, sink literals) from the search's module. Mitigation (C3(b)):
  `my9.py` is written from the definitions; `test_my9.py` checks (i) on 300 random integer configurations every GP relation
  holds as an exact determinant identity and satisfies my CNF, sinks decode correctly; (ii) col9's 1,260 GP relations are
  semantically identical to mine (all 64 sign patterns each: 0 mismatches); (iii) sink literals equal; (iv) `gain_of` equals my
  gain on 20,000 random maps (`logs/test_my9.log`).

## C3 — Recheck

**(a)** `verify_leaves.py` unchanged, batches of 20, chunks of 500 leaves (`scripts/run_c3a.sh`, logs `c3a/*/verify_*.log`,
`logs/c3a_summary.log`): pp 691/691 distinct batches UNSAT + `s VERIFIED` (10 repeated after a restart), pm 249/249; partition
OK for roots [22,1] and [22,−1]; max φ 5. pm proof bytes 492,491,581 = the record's figure exactly. Proofs deleted.
Own partition check (`logs/partition_check.log`): var 22 = (0,2,3,4), var 1 = (0,1,2,3); both files: no repeated/non-heptagon
literals, 0 overlapping pairs (all ≈ 9.5 M + 12 M pairs), volume exactly 1/4 of 2³⁵ each ⇒ exact partitions; the two roots
form the half χ(0,2,3,4) = +. Sanity: each of the 871,680 + 871,680 GP heptagons of `H.bin` in exactly one leaf; per-leaf
counts = recorded nH. 2,295 (pp) and 530 (pm) leaves contain no GP heptagon (E3).

**(b)** Own encoder (`my9.leaf_violation_cnf`: full Tseitin sinks, exact class-value indicators, minimal sink patterns — no
counter; colex variable numbering), own CaDiCaL + drat-trim, one CNF per leaf (`scripts/c3b_run.py`, `c3b/results.jsonl`,
`logs/c3b_summary.log`). Sample 184 leaves: all 78 FS35 leaves, all 12 max-depth leaves (pp depth 34 ×4, pm depth 28 ×8) plus
depths 27–33, FS13/FS19 samples, the leaf with most φ entries, uniform samples. **184/184 UNSAT, 184/184 DRAT VERIFIED.**
Non-vacuity control on every leaf: same CNF with P−1 ("some edge tight or violated"): 172 SAT, each model decoded from scratch
— 0 GP violations, cube satisfied, recomputed edge value exactly 0 (tight); the 12 UNSAT are exactly the 12 sampled leaves
with no GP heptagon (`logs/c3b_ctrl_unsat_detail.log`). So the encoding is neither vacuous nor slack.

**(c)** Reviewed `rate.c` + one dump line (`scripts/rate_ref_dump.c`, diff = 2 lines), edge check `scripts/c3c_chain.py`
(`c3c/chain_*.out`):

| heptagon (mask, H.bin idx) | leaf | states / edges | max over edges of 2W−3+φ−φ′ | violations | rate.c |
|---|---|---|---|---|---|
| 24341356245 (1135182) | pp #2209, FS35 | 7,468 / 55,368,656 | **0** | 0 | YES, range 4; W₁₄ = 23 |
| 23804157237 (1117325), has a 3/2 2-cycle | pp #3916, FS11 | 7,690 / 58,696,956 | **0** | 0 | YES, range 3 |
| 12165866794 (2346856) | pm #1884, FS35 | 7,686 / 58,613,380 | **0** | 0 | YES, range 4 |

The 8/5 certificate's leaf for each of these heptagons was also checked: max exactly 0, no violations.

## C4 — Negative controls

**(a) Tampering** (`scripts/c4_tamper.py`, `logs/c4_tamper.log`), 8 random non-empty pp leaves:
T1 φ lowered by 1 at the K-class of a decoded tight edge (5 leaves where φ > 0 there), T2 φ raised by 1 at its J-class (8),
T3 class list shortened one level (8): **every tampered leaf SAT in the project checker and in my encoder**; untampered
leaves UNSAT + VERIFIED in both. Partition tampering on the full pp file — T4 cube widened, T5 leaf deleted, T6 literal flipped,
T7 leaf duplicated: **all FAIL** in the project partition check and in mine; untampered OK.

**(b) Below 3/2** (`scripts/find_cycle.py`, `c4_cycles.py`, `logs/c4_*`). With my encoder I found periodic span-1 windows
(state of the last column point = state of the first) in the covered half:
- H = 23804157237: 2 columns, gains (3, 0); H = 21295764907: 4 columns, gains (2, 0, 1, 3). All GP relations re-checked.
Repeating a cycle gives span-1 windows of every length (each column constrains only its own 9-set; the shared states are equal),
so any potential at rate P/Q for any cube and any class quotient containing H needs Σ_cycle (Q·g − P) ≤ 0; at 29/20 the sums
are +2 and +4 > 0. **Hence no certificate of this kind exists below 3/2 for these cubes — the slope 3/2 is optimal for the
relaxation** (also: L(2m) ≥ 3m). Consistently, the 3/2 leaves are exactly tight along both cycles (φ along cycle 0,3,0 and
3,4,1,0,3; every edge value 0). Project checker on those leaves: φ×10 at 30/20 UNSAT + VERIFIED (same rate), φ×10 at 29/20
**SAT** (rejected). On 40 random pp leaves at 29/20 (φ×10): 34 SAT; the 6 UNSAT are all empty cubes (no GP heptagon, φ = 0);
at 30/20: 40/40 UNSAT + VERIFIED. The project's search (`below_check.py`, exact chain of H = 23804157237, trigger 40):
3/2 → POT, max φ 3 (2 s); **29/20 → WALK** (31 columns, gain 47, 20·47 − 29·31 = 41 > 40) in 47 s. The checker does not
accept too easily.

## C5 — Lemma S (by hand)

Window: heptagon h₀..h₆, column points c₀ < … < c_k, χ alternating, span-1 GP. Define the new order with c′_i = c_{k−i} and
χ′(t) = −χ(t) for every tuple t of points (the alternating map is negated; only the reference order of column points changes).
1. GP: every 3-term relation is a statement about products of two χ-values of one alternating map; whether written in the old or
   the new order, the three terms of a relation are the same up to one common sign (the Plücker identity is permutation-
   covariant), so "not all equal" is order-independent; negation leaves every product unchanged. The relevant 9-sets
   {H, c′_{q−1}, c′_q} = {H, c_{k−q+1}, c_{k−q}} are the old ones. So χ′ is a span-1 GP window.
2. Gain: new column q has J′ = c_{k−q+1}, K′ = c_{k−q}. χ′(r,r+1,J′,K′) = −χ(r,r+1,c_{k−q+1},c_{k−q}) = χ(r,r+1,c_{k−q},c_{k−q+1}),
   i.e. the old G of column k−q+1. Replacing entry 0 or 1 by h₀: same computation, equal to the old replacement. Replacing J′
   (entry 2): χ′(r,r+1,h₀,c_{k−q}) = −χ(r,r+1,h₀,c_{k−q}) = χ(r,r+1,c_{k−q},h₀) = old replacement of entry 3 (K); symmetrically
   entry 3 ↔ entry 2. So the sink condition and sign are identical: gain′(q) = gain(k+1−q); total gain preserved; k preserved.
3. Heptagon: χ′(S) = −χ(S) for S ⊂ H (order unchanged), so H ↦ −H (GP iff H GP), and χ(0,2,3,4) flips: the half − maps onto +.
   States are negated and reversed; free start is preserved (any start, any end).
Hence max gain over windows with H in the − half = max over the + half, and the + half certificate bounds all windows.
Numerics (`scripts/lemmaS_test.py`, `logs/lemmaS_test.log`): 127 of 127 SAT-sampled windows, k = 1..4 (all span-1 relations of
the window, not single columns) — GP, reversed gains, negated heptagon, negated reversed states, half flip. Control without
negation (`logs/lemmaS_control_nonneg.log`): column-gain identity fails in 24 of 24 windows with non-zero gains.

## C6 — The exact statement and the constant

What Addendum 37 needs (README §2–3): L(k) = max total gain of k consecutive columns over sign maps satisfying the 3-term GP
relations of every 6-subset of each 9-set {h₀..h₆, c_{q−1}, c_q} (span-1), free start, column points +C_j, rows h_r h_{r+1},
r = 1..5, sinks relative to h₀ with in-place replacement; used only as an upper bound for k_t = V − 5t − 8 ≥ 1 (Lemma 37.2), the
mirror handling −Σε. P496's L is exactly this object (ngon.py semantics, which batch 34 showed byte-identical to the published
encoding R; col9/verify_leaves = same semantics, C2). It is NOT the all-GP L₇ (that is smaller, so nothing is lost) and no
"rows 1..5 only of a larger polygon" variant is involved. The certificate proves the bound for every k ≥ 1, as needed.

Recomputation (`scripts/u7_new.py`, own code, exact integers/fractions; `logs/u7_new.log`):
- floor((3k+5)/2) for k = 1..15: 4,5,7,8,10,11,13,14,16,17,19,20,22,23,25 — ≥ every published value; tight at k = 2,4,6,8,9,10,11,12,14,
  and at 13, 15 against A37's stated lower bounds L(13) ≥ 22, L(15) ≥ 25 (so L(13) = 22, L(15) = 25 follow, given those models;
  I did not re-check the k = 13, 15 models — E6).
- New G = subadditive closure of table ∪ bound = pointwise min(table, floor((3k+5)/2)) for all k (proved: every split costs
  ≥ (3k+6)/2). max_k G(k) − 3k/2 = 5/2.
- **Closed form: U7(V) ≤ Q(V) = (3/20)V² + (1/20)V + 17/5 for every V ≥ 7** (h(B) has derivative 25/4 > 0 at B = (V−4)/5).
- Direct evaluation V = 7..20,000: new U7 < A37's U7 for **every V ≥ 23** (first strict at V = 21; 15 values ≤ 22 not
  better); new U7 < ⌊(V−4)(V+1)/6⌋ (Theorem 27.1) for **every V ≥ 25** (was 46); the closed form alone beats 27.1 from V ≥ 41
  ((V−4)(V+1)/6 − 2/3 − Q = V²/60 − 11V/20 − 71/15). Values: V = 46: 313 (A37: 327, 27.1: 329); 101: 1526; 201: 6056; 1001: 150,296;
  20,000: 59,999,996 (ratio → 0.15).
- The unreviewed `p496_threshold_thr.py` (staged from the PC) gives the same thresholds (V ≥ 23, first strict 21, V ≥ 25) and
  table values (`logs/c7_threshold_theirs.log`), but its closed form is unfinished (last line a dead sympy stub) — E5.

## C7 — Other half (P496-B)

`otherhalf/leaves_3_2_mp.jsonl` (sha256 `86699eea…5da8`, 4,779 leaves, root [−22, 1], staged from the PC 05:56 UTC):
project checker unchanged, batches of 20: **239/239 UNSAT + s VERIFIED**, partition OK, max φ 5 (`logs/c7_summary.log`). Own
partition check: exact (0 overlaps, volume 1/4), 871,680 GP heptagons each covered once, nH as recorded, 600 empty leaves.
Own encoder on 41 leaves (all 20 FS35, all max-depth (31), all FS19, 15 uniform): 41/41 UNSAT + DRAT VERIFIED; controls 38 SAT
tight (0 GP violations), 3 UNSAT (`logs/c7_mysample_summary.log`). (The tree2_mp.log reports 1,455 leaves for the resumed part
only; the file holds the whole sub-root.) **(−22, −1): pending** — `leaves_3_2_mm.jsonl` still open on the PC at report time.

## Findings

- **E1 (info)** verify_leaves.py is not code-independent of the search (shares col9.py). No error: col9's GP clauses, sink
  literals and gain are semantically identical to an independent encoder validated on real configurations, and that encoder
  reproduces every verdict (225 leaves). Fix: say so in the record.
- **E2 (info)** The checker trusts the header's FSLIST and the leaf's `fs`. Harmless for soundness (any FS gives a valid class
  function). No fix needed; mention in the write-up.
- **E3 (minor, wording)** 2,295 + 530 (+ 600 in mp) leaves are cubes with no GP heptagon; their UNSAT is legitimate but
  vacuous. The record's leaf counts should say so.
- **E4 (minor, record)** RECORD §6/§7 list the below-3/2 control as not done. Now done (C4(b)): explicit 3/2 cycles prove no
  certificate below 3/2 exists for their cubes; checker and search both reject 29/20. Update the record.
- **E5 (minor)** `p496_threshold_thr.py`: numbers correct, closed form missing. Use: |deg| ≤ (3/20)V² + V/20 + 17/5 (V ≥ 7);
  better than Theorem 37.1 for every V ≥ 23 and than Theorem 27.1 for every V ≥ 25.
- **E6 (info)** Corollary L(13) = 22, L(15) = 25 holds only together with A37's k = 13, 15 lower-bound models (not re-checked here).
- **E7 (info)** Lemma S is now proved by hand (C5) and, for (−22, +1), bypassed by a verified direct certificate; the last
  quarter (−22, −1) still relies on Lemma S until P496-B finishes.
- Housekeeping: running the project checker wrote `__pycache__/col9.cpython-313.pyc` inside docs/src (not covered by the
  SHA256SUMS; all listed files still verify).

## Compute

Cloud container only, 2 shared cores, all jobs `nice -n 19`, single-threaded, every job < 25 min. Checker re-runs ≈ 50 core-min
(3,017 s of chunk wall time, plus overlap), own-encoder leaves ≈ 25 core-min, rate.c 3 × 14–16 min, cycle/tamper/control/
partition/U7 ≈ 25 core-min. Total ≈ 2.6 core-hours, wall ≈ 1 h 20 min (05:31–06:50 UTC, two server restarts). Disk peak < 100 MB
(all DRAT proofs deleted after VERIFIED).

## Plain-language summary

The claim is that a heptagon block can gain at most 3/2 per column on average, precisely 2·(gain of k columns) ≤ 3k + 5. I
re-ran the author's checker with solver builds of my own on all 18,788 pieces (all pass with checked proofs), wrote a separate
checker from scratch and tested 225 pieces with it (all pass, and each one is shown to be tight, so it is not passing for a
trivial reason), compared three heptagons against the slow exact computation (no edge breaks the scoring tables), proved the
mirror symmetry by hand, and checked that tampered certificates are rejected. I also did the missing control: some heptagons
have repeating patterns that gain exactly 3/2 per column, so no certificate below 3/2 can exist, and the checker correctly
rejects one at 1.45. The bound is exactly what Addendum 37 needs; it lowers the constant from 23/140 ≈ 0.164 to 3/20 = 0.15,
with |deg| ≤ 0.15V² + 0.05V + 3.4, better than the published bound for every V ≥ 23 and than the old 1/6 bound from V = 25.
One quarter of the half computed directly on the PC is verified; the last quarter is still running, and Lemma S covers it.
