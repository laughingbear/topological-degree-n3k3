# REPORT — cold review of the gluing bundle (2026-12-04)

Referee: Claude (cold; nothing but `gluing-review-2026-12-04.zip` was read). All code and logs of this review are in `referee-gluing-2026-12-04.zip`
(`README-referee.md` there says what each script does). Everything below is inside the transfer relaxation, as in CLAIMS.

## Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | **GL (Gluing Lemma)**, hand proof | **CONFIRMED WITH FIXES** — the proof is correct; three wording fixes, one missing one-line lemma (shift invariance) needed when GL is applied to segments |
| 2a | **B3′**: max_T′ S(0,1,2) ≤ V − 4, every odd V ≥ 9 | **CONFIRMED** (sharp for V = 9..31) |
| 2b | **B4′**: max_T′ S(0,1,2,3) ≤ 3b − 4, every odd V ≥ 11 | **CONFIRMED** (sharp for V = 11..31) |
| 3a | **T″ gluing** (hand step) | **CONFIRMED** |
| 3b | **Defect chain** (`defect.py`): charging, distributivity, end vectors, FIX/coverage untouched | **CONFIRMED** — no error found in the audit; every table reproduced by an independent encoder |
| 3c | **max_T″(3-block; D) ≤ V − 5 + 2\|D\|, max_T″(4-block; D) ≤ 3b − 5 + 2\|D\|** | **CONFIRMED WITH FIXES** — true, but it adds nothing to B3/B4 + B3′/B4′ (see §3.4); two statements in the text around it are wrong ("controls", "blocks cost 0") |
| 4 | **Job 024 code** (no result claimed) | **REVIEWED, no verdict on a result** — inside one run I found no path that accepts a case without its chain check or records an uncovered φ as covered. Across runs there are such paths (resume files, statuses, UNRESOLVED), so the final step must follow the eight requirements of §4.4; one of them matters at once: `verifyB.py` overwrites files of the same level. |

Nothing was found that refutes a claim. What I could not do is in §5.

---

## 1. Gluing Lemma

### 1.1 The proof, step by step
- **(i) split** — correct. S_U is a sum over fans u ∈ U; grouping by piece is exact. The set of slots of a fan (`E.terms()`: edges j = u+2 … u−3,
  V − 4 of them) depends only on u and V, never on U or on the ordering.
- **(ii)** — correct. `Enc.lit(T, N)` is `tsign(T) · (−1)^{|T∩N|} · var(sorted T)` and a slot is a function of its four literals only. With
  N_u = D_i ⊔ (A_i before u) the sign factors multiply, so the i-th sum is S_{A_i}(χ^{D_i}) exactly. This needs only D_i ∩ A_i = ∅.
- **(iii)** — correct: every GP relation of T′(A_i) (six-set inside F_{A_i} ∪ {j, j+1}, pair meeting A_i) and every (R) of T′(A_i) (5-set inside
  F_{A_i} meeting A_i) is a relation of T(U).
- **(iv)** — correct. In a three-term GP relation with common pair s and remaining points a<b<c<d the six brackets are
  [s a b][s c d], [s a c][s b d], [s a d][s b c]. A point of s lies in all six brackets (each product keeps its sign); each of a, b, c, d lies in
  exactly one bracket of each product (all three products flip together). "Not all three terms equal" is preserved. The (R) relations of T′(A_i) are
  inside F_{A_i}, and D_i ∩ F_{A_i} = ∅, so their brackets are untouched.

The lemma follows. The hypothesis actually used is **A_j ∩ F_{A_i} = ∅ for j < i** (weaker than pairwise disjoint fixed blocks) plus
"ordered piece by piece".

### 1.2 The three points CLAIMS asked about
- **(a) GP invariance in the code's convention — yes.** Reorientation in the code is var ↦ −var on the 4-sets containing d; `tsign` does not
  change. Test (`t1_conventions.py`, part B): the full GP clause set of the windows (V = 13, U = (0,1,2)) is mapped to itself by the reorientation
  of each of the 13 points; every single GP relation (16 forbidden patterns; all six-sets and pairs at V = 9) is mapped to itself; the (R) clause set
  is **not** invariant under any single reorientation (so T′ really is needed).
- **(b) the twist — yes.** 2000 random (T, N): `lit(T, N) == tsign(T)·(−1)^{|T∩N|}·var`. And tp's slot sum equals my explicit evaluation of S on
  random χ for four shapes including two that wrap around the seam (part C).
- **(c) other dependence on D_i — none.** Which edges are "fixed" or "arc" never enters S (only the FIX/ARC split of the chain). Labels enter
  only through `tsign` of a tuple reduced mod V, which is the alternating function evaluated on that tuple; D_i enters only through |T ∩ N_u|.

Also checked: tp's (R) and GP clauses are satisfied by 200 random real acyclic chirotopes (points (1, x), x ∈ R³, V = 9) and are, as clause sets,
**identical** to the ones my encoder generates from the general Grassmann–Plücker sum (part A, 20 412 clauses at V = 9; part D for T, T′, T″ on five shapes).

### 1.3 Numerical attack (own encoder, V = 9..15) — could not break it
| V | pieces, in order | max_T(U) (mine = tp.py) | Σ max_T′ (GL bound) | Σ max_T″ | each piece: max over T(U) of its twisted sum → max_T′ of the piece |
|---|---|---|---|---|---|
| 9 | 0,1,2 ∣ 5 | 5 | 8 | 7 | 4 → 5, 3 → 3 |
| 9 | 0,1 ∣ 4 | 5 | 7 | 7 | 4 → 4, 3 → 3 |
| 9 | 0 ∣ 3 ∣ 6 | 6 | 9 | 9 | 3 → 3, 3 → 3, 3 → 3 |
| 9 | 0 ∣ 3 | 5 | 6 | 6 | 3 → 3, 3 → 3 |
| 9 | 8,0 ∣ 3,4 | 5 | 8 | 8 | 4 → 4, 4 → 4 |
| 11 | 0,1,2 ∣ 5,6,7 | 8 | 14 | 12 | 6 → 7, 6 → 7 |
| 11 | 0,1 ∣ 4,5 ∣ 8 | 8 | 16 | 16 | 6 → 6, 6 → 6, 4 → 4 |
| 11 | 0,2 ∣ 5,7 | 10 | 14 | 14 | 7 → 7, 7 → 7 |
| 11 | 0,2 ∣ 5 | 9 | 11 | 11 | 7 → 7, 4 → 4 |
| 11 | 1,0,2 ∣ 5,6 | 8 | 13 | 12 | 6 → 7, 6 → 6 |
| 11 | 10,0,1 ∣ 4,5 | 8 | 13 | 12 | 6 → 7, 6 → 6 |
| 13 | 0,1,2,3 ∣ 6,7 | 12 | 19 | 18 | 10 → 11, 7 → 8 |
| 13 | 0,1,2 ∣ 5,6,7 | 12 | 18 | 16 | 8 → 9, 8 → 9 |
| 13 | 0,1,3,4 ∣ 8 | 13 | 18 | 16 | 11 → 13, 5 → 5 |
| 13 | 0,2 ∣ 5,6,7 | 13 | 18 | 17 | 9 → 9, 8 → 9 |
| 13 | 12,0,1 ∣ 4,5,6 | 12 | 18 | 16 | 8 → 9, 8 → 9 |
| 13 | 5,6,7 ∣ 0,1,2 | 12 | 18 | 16 | 8 → 9, 8 → 9 |
| 13 | 8 ∣ 0,1,3,4 | 13 | 18 | 17 | 5 → 5, 12 → 13 |
| 15 | 0,1,3,4 ∣ 8 | 17 | 23 | 20 | 14 → 17, 6 → 6 |
| 15 | 8 ∣ 0,1,3,4 | 17 | 23 | 21 | 6 → 6, 15 → 17 |

20 shapes satisfying the hypothesis (full table incl. the 9 violating ones: `logs/t1_gl_summary.md`).

For every shape: max_T(U) agrees between my encoder and tp.py; the split identity holds on the maximiser; χ^{D_i} satisfies T′(A_i) and T″(A_i; D_i);
and — the sharp test — **for each piece, the maximum over all χ ∈ T(U) of that piece's twisted sum is ≤ max_T′(A_i)** (and ≤ max_T″(A_i; D_i)).
Worth noting: at V = 15, U = (8 | 0,1,3,4) the twisted sum of the gap-1 piece reaches 15 over T(U) while max_T(0,1,3,4) = 14 and
max_T″((0,1,3,4); {8}) = 15. So piece-by-piece gluing with plain T is false, and T″ is exactly tight there.
I also ran nine shapes that violate the hypothesis (overlapping fixed blocks, an earlier point inside the later piece's fixed block, interleaved
points as singleton pieces). None broke the inequality at these sizes, so the numerics do not show that the hypothesis is necessary — only the proof uses it.
Not done: three heavier shapes were stopped unfinished on this 2-core machine — V = 13: (0,1 ∣ 4,5 ∣ 8,9), (0,1,2,3 ∣ 7,8,9); V = 15: (0,1,3,4 ∣ 7,8) —
and seven more queued shapes at V = 13/15 were never started. No result for those, in either direction.

### 1.4 Fixes for §1
1. **§0, slot:** "edge j with j, j+1 ∉ {u}" → "j, j+1 ∉ {u−1, u, u+1}" (the code uses j = u+2 … u−3: V − 4 edges per fan).
2. **Missing lemma (needed for "Segments").** B3′/B4′ are proved for U = (0,1,2), (0,1,2,3). A segment of U sits elsewhere, and the sorted-label
   brackets are not literally shift-invariant (the "seam"). Add: *"x ↦ x+1 maps T(A), T′(A) and S_A to T(A+1), T′(A+1) and S_{A+1} after
   reorienting the one point that crosses the seam; hence max_T′ S_A is shift-invariant."* Proof: (R), GP and slots are all written through the
   alternating function on tuples reduced mod V; in sorted-label variables the shift is var ↦ −var on the 4-sets containing V−1, which is a
   bijection of sign vectors. Verified as an equality of clause sets (part E, T and T′, three shapes incl. a wrapping one) and numerically
   (max_T′ of (5,6,7), (12,0,1), (11,12,0) at V = 13 and (6,7,8,9), (14,0,1,2) at V = 15 equal those of (0,1,2), (0,1,2,3)).
3. **"in sorted order of segments":** a segment that wraps the seam (e.g. {V−1, 0, 1}) is not an interval in sorted label order. Say "each segment
   in its cyclic order". (Observed, not proved and not claimed: max_T′ and max_T of the 3- and 4-block were the same for every internal order I
   tried — 5 orders of the 3-block at V = 13, 3 at V = 17, 4 orders of the 4-block at V = 15, 3 at V = 19, and the sorted order (0,1,12) of a wrapping
   segment. B3′/B4′ as proved cover only the increasing order.)
4. Optional: state the hypothesis in the weaker form actually used (A_j ∩ F_{A_i} = ∅ for j < i).

---

## 2. B3′, B4′

### 2.1 Reruns
Both README commands rerun; outputs are **identical** to `verify_T3.json` / `verify_T4.json` (all fields except the timing): FIX range exactly
−1..1 / −2..2 (V = 21, 25, both solvers), union covers each level, each kept case needed, all chains OK at V = 25 with Glucose 4, control fires at
levels 0, 1 (B3′) and −1, 0, 1, 2 (B4′), direct checks 16 and 52 with 0 violations.

### 2.2 Does `RINF=1` implement T′ exactly, and is every part done in T′?
- **Yes.** The diff of `gluing/tp.py` against the reviewed base is three lines in `Enc.__init__` and one line in `add_R`
  (`if self.RINF and not set(Q) <= self.FIX: return`). With RINF unset the clause list is identical to the base's; with RINF=1 the clause set of
  `build(V, U, 'transfer')` equals the clause set of T′ generated by my encoder from the definition in CLAIMS §0 (five shapes).
- **FIX range / coverage:** the FIX model contains only relations inside F, which are the same in T, T′ and T″. So these parts do not depend on
  the switch at all. **Chains:** `chaingen2.Model` builds its relations through `tp.Enc`, which reads the env at construction, so step and end
  models are T′ models. **Negative control:** same tables. **Direct checks:** `tp.build(Vr, U, 'transfer')` under the same env = full T′ instance.
- `verifyB.py`, `cover3b.py`, `chaingen2.py` in `gluing/` are byte-identical to `reviewed_base/`.

### 2.3 Independent verification
- **Coverage without SAT** (`t2_cover_brute.py`): all 2⁵ (3-block) and 2¹⁵ (4-block) sign vectors on the fixed 4-sets enumerated; 30 and 3120
  satisfy the relations inside F; FIX histogram {−1: 3, 0: 24, 1: 3} and {−2: 3, −1: 488, 0: 2138, 1: 488, 2: 3}; every one lies in a cube of
  its level. Same for the base covers used in §3.
- **Chains with my own models** (`t2_chain.py`): a T′ step model is the T model with (R) dropped at both new points. My tables (own encoder,
  MiniSat, V = 23, step at arc[3], FIX = f by a sequential-counter "equals") are **entry-by-entry equal** to the bundle's RINF=1 tables (Glucose 4,
  V = 25, step at arc[1]) for all 4 + 23 cases. All-lengths check redone by brute force for every n ≤ 200 of the right parity plus a period
  certificate: all pass with target n + 1 − f / ⌊3n/2⌋ + 1 − f.
- **Exact maxima, own encoder** (`t2_maxima.py`): max_T′ = V − 4 for V = 9, 11, …, 31 and max_T′ = 3b − 4 for V = 11, …, 31; max_T = one less in
  every case. So both bounds are sharp, including V = 9 (B3′), which the bundle's direct checks (V = 11..17) do not touch.

### 2.4 The levels where the control does not fire
B3′ level −1 and B4′ level −2 are single cases with an empty cube whose chain bound is strictly below the target (minimum slack over all n ≤ 200:
1 and 2). Target − 1 is therefore still met and the control cannot fire. Harmless: those levels simply are not where the bound is attained.

### 2.5 Fixes for §2
5. "Exact T′ maxima are always T max + 1 (V = 13..25)" — I get this for V = 9..31 (3-block) and 11..31 (4-block); the range can be widened.
6. `verifyB.py` prints no single verdict and does not itself assert "level files = feasible FIX values"; a reader has to compare `fix_range` with the
   list of level files by eye. Fine here (I compared), but see §4.4 for job 024.

---

## 3. T″ gluing and the defect chain

### 3.1 Hand step — correct
T′(A) ⊆ T″(A; D) ⊆ T(A) as relation families (D ∩ F_A = ∅ keeps every (R) inside F_A). GP is reorientation-invariant; an (R) that survives in
T″(A_i; D_i) contains no point of D_i, so its five brackets are unchanged by reorienting D_i; and every relation of T″(A_i; D_i) is a relation of T(U).
So χ^{D_i} ∈ T″(A_i; D_i) and max_T(U) ≤ Σ_i max_T″(A_i; D_i). Checked numerically in the table of §1.3 (column Σ max_T″) and by
`t3_p139.py`: the maximum of B's fans twisted by A, in T″, equals the untwisted one in all 11 runs.

### 3.2 `defect.py`, line by line
- **Models (l. 16–23).** `tp.DROP` makes `add_R` skip every 5-set meeting DROP; `chaingen2` and `defect.py` import the same `tp` module object.
  A window F ∪ {j, j+1} contains no point of D other than j, j+1 themselves, so "drop the (R) containing j", "…j+1", "…either" are exactly the T″
  step models for the four possibilities D ∩ {j, j+1}; the end models likewise for a0 ∈ D, aL ∈ D. Clause-set equality with my T″ encoder: part D
  of `t1_conventions.py`. **Every (R) dropped by T″ is dropped in the table used at that step**, including 5-sets with a D-point plus fixed points
  and 5-sets with two D-points (those lie in one window and are dropped in W_LR). More to the point for soundness: every relation a table *keeps*
  is a relation of T″(B; D).
- **Charging (l. 54).** For a fixed D put x_i = [arc_i ∈ D]. The true chain bound is L^{x_1} ⊗ W^{x_1x_2} ⊗ … ⊗ W^{x_{n−1}x_n} ⊗ R^{x_n}. A point
  arc_i ∈ D appears as the right point of the step (or left end) before it — charged kR once — and as the left point of the step (or right end)
  after it — charged kL once. Ends: L_rel − kR and R_rel − kL. So each point of D is charged kL + kR exactly once and the product of the charged
  tables equals the true product minus (kL + kR)|D|. Adjacent steps share the point but charge different halves; it cannot be charged twice and
  cannot escape, because for a given D the word is forced.
- **Distributivity.** Each charged table of the forced word is ≤ the entrywise max (Lm, Wm, Rm), and max-plus products are monotone, so
  true bound ≤ bound(Lm, Wm, Rm; n) + (kL + kR)|D|. Wm also allows inconsistent words (a step relaxing a point its neighbour does not); that only
  enlarges the max. `sub` leaves −∞ entries alone; `emax` is entrywise. I also checked W ≤ W_L, W_R ≤ W_LR and L ≤ L_rel, R ≤ R_rel entrywise in
  all 120 cases.
- **Period check (l. 30–43):** same argument as verifyB (v W^PER ≤ v + INC componentwise, with finiteness), both residue classes for slope 3/2.
- **FIX level, coverage, cubes.** Fixed-edge windows are F itself (`Shape.fix_edges` = edges with both ends in F) and D ∩ F = ∅, so the FIX model,
  the level sets and the coverage are those of B3/B4. CLAIMS gives the reason as "D-points are ≥ 3 from B's points"; the actual reason is D ∩ F_B = ∅
  (distance ≥ 2 is enough), and the chain is valid for D-points adjacent to the fixed block as well. `defect.py` does not re-check coverage; I
  re-ran the reviewed `verifyB.py` on `res_c0_*` / `b4_c0_*` (all levels covered, chains OK, 36 and 220 direct checks, 0 violations) and the
  brute-force coverage of §2.3.
- Cosmetic: `K = KR` is unused; `def_B*_k0.json` come from the older one-charge version (key `K`).

### 3.3 Reruns and independent recomputation
- **Bundle reruns:** B3 and B4, charges (1,1), (0,0), (1,0), (0,1), CaDiCaL and Glucose 4 at V = 25, plus (1,1) with Glucose 4 at V = 29 — 18 runs.
  (1,1): 0 failures of 11 and of 109. Failures (0,0)/(1,0)/(0,1): 7/5/5 and 82/74/72, the same with both solvers. Per-case results (ok, fail_n,
  fail_bound) identical to all 12 stored `def_*.json`.
- **Own tables** (`t3_tables.py`): all eight tables of all 120 cases built with my encoder (MiniSat 2.2, V = 23, step at arc[3] instead of arc[1])
  are entry-by-entry equal to the bundle's (CaDiCaL, V = 25). My own max-plus check (brute force to n = 200 + period certificate) gives the same
  pass/fail counts for all four charge pairs.
- **Direct T″ maxima, exhaustive in D** (`t3_direct.py`, own encoder): for **every** subset D of the arc —
  3-block V = 9, 11, 13, 15 (16 + 64 + 256 + 1024 sets), 4-block V = 11, 13, 15 (32 + 128 + 512), and all |D| ≤ 2 at V = 19 (106 + 92) —
  direct max_T″(B; D) ≤ word-by-word chain bound (my tables) ≤ claimed bound. **0 violations in 2230 instances.** The word bound exceeds the direct
  maximum by at most 1.

### 3.4 What the result is worth, and two statements to correct
7. **The claimed bounds follow from B3/B4 and B3′/B4′ without any chain.** Since T′(B) ⊆ T″(B; D), max_T″(B; D) ≤ max_T′(B) = base + 1 for
   every D, and base + 1 ≤ base + 2|D| as soon as D ≠ ∅; for D = ∅ it is B3/B4. The exhaustive data agree: the excess over the base is never
   more than 1. So for blocks the "sharper gluing" is not sharper than T′ gluing. `defect.py` is correct and now well tested, and it will matter for
   gap-1 (where p139a shows T″ far below what T′ would allow), but §3's "Claimed" line should say that for blocks it is dominated by §2.
8. **"(0,0), (1,0), (0,1) FAIL … (controls)".** Only (0,0) is a control of a false statement: max_T″ = base + 1 does occur (3-block: D = {arc[0]};
   4-block: D = {6, 7} at V = 11). The statements behind (1,0) and (0,1) — "≤ base + |D|" — are **true** (by item 7). Their chains fail because the
   relaxation is lossy, not because charge 1 per point is insufficient. Call them "the chain needs both charges", not "controls".
9. **"blocks cost 0" (data remark) is false for the 4-block.** max_T″((0,1,2,3); {6,7}) = 8 at V = 11 while max_T = 7; likewise D = {6,7,9} at
   V = 13 (11 vs 10) and D = {6,7,9,11} at V = 15 (14 vs 13). These D are legal gluing positions (≥ 3 from B). Confirmed by my encoder and by the
   bundle's own `twisted2.py … alone noRA` / `twisted noRA`. For the 3-block the remark holds for every D ⊆ arc[1:−1] at V ≤ 15 (exhaustive) and
   |D| ≤ 2 at V = 19; there the excess is 1 exactly when D contains an arc end point. p139a's five block lines (V = 17..21) all show cost 0; it just did not
   sample the bad sets.
10. README: `python3 -I twisted2.py …` (defect/ section) fails with `No module named 'tp'`; it must be `PYTHONPATH=. python3 twisted2.py …`,
    as the first paragraph of the README says. Also p139a was produced with mode `alone noRA`, not `twisted noRA` (same numbers, by 3.1).
11. I reproduced 16 p139a values (8 runs, each in T and in T″: gap-1 with A = {7}, {8}, {8,9}, {8,9,10}, {7,10,13}, and three block runs) with my
    encoder: all equal. The data remark "gap-1 costs ≤ 1 per earlier point" matches all 16 gap-1 runs in the file.

---

## 4. Job 024 (code review; no result claimed)

### 4.1 Inside one run: can an unchecked case be accepted, or a φ recorded as covered when it is not?
I found no such path.
- A case is appended (l. 169) only as (cube, cb) where the last successful `chain_ok` call was on exactly that pair: `find_bits` returns bits only
  after `chain_ok(cur, b)`, and the shrink loop drops a literal only after `chain_ok(trial, cb)`.
- `block(cube)` blocks exactly the cube of an accepted case. `block(phi)` for an unresolved φ blocks one full sign vector and puts it in
  `unresolved`, which is saved.
- The part constraint only restricts which φ the enumerator returns; cubes are chain-checked without it, so a case is valid globally.
- `Real` (c): right family (`tp.build(Vr, U, 'transfer')` = T), right split (FIX = slots on `fix_edges`, ARC = the rest), right threshold
  (ARC ≥ tgt(Vr − 7) + 1 with FIX ≥ f and FIX ≤ f; |F| = 7, m = Vr − 7 = 4, 6, 8). Totalizer indices are in range for all levels at V = 11, 13, 15.
  A SAT answer is a real counterexample to the level statement. (Unlike cover3b, line 51 has no guard on the `ft.rhs` index; not a problem for this U.)

### 4.2 The fork/pipe cap (`find_bits_capped`)
Read and tested with the function's source taken verbatim and stub searches (`t4_forktest.py`):

| situation | behaviour | safe? |
|---|---|---|
| child returns bits / None | passed through, child reaped | yes |
| child raises, calls sys.exit, returns something unpicklable | parent raises `RuntimeError` | yes (fail-stop) |
| child killed (SIGKILL, e.g. OOM) or segfaults | pipe EOF → "child died" → `RuntimeError` | yes (fail-stop) |
| timeout | child killed and reaped, `(None, True)` → UNRESOLVED | yes |
| child finishes right at the cap | sometimes result, sometimes UNRESOLVED (3 of 5 trials discarded a finished result) | yes (conservative) |
| result larger than the pipe buffer | received completely | yes |
| parent killed while waiting | **child keeps running as an orphan, uncapped** | resource leak only |

Partial pipe data cannot be mistaken for a result: `recv` either gets a whole pickled message or raises. Solver state: the child gets a
copy-on-write copy of the parent's solvers and never touches them (find_bits builds its own); it leaves with `os._exit`, so no destructor or
buffered write of the parent is replayed. None of these paths returns bits that were not chain-checked in the child. Things to know, not errors:
- **The accepting chain check for (cur, cb) runs in the child; the parent trusts the pipe.** If no literal can be dropped, the parent never runs
  `chain_ok` on the accepted pair itself. Cheap hardening: one `chain_ok(cube, cb)` in the parent before `cases.append`.
- **The cap is not a cap on a case.** The shrink loop (l. 165–168) runs up to |cur| uncapped `chain_ok` calls in the parent.
- **A child crash kills the task** (uncaught `RuntimeError`), the JSON keeps status `RUNNING`, and `pool024.py` ignores return codes and does not
  restart it. I saw the stale `RUNNING` status in a trial run that was stopped from outside.
- **Runs are no longer reproducible from the seed** (what is UNRESOLVED depends on machine load).
- Orphans: `run.sh`'s `timeout` kills only `pool024.py`; `cover024.py` tasks and their forked children survive it.

### 4.3 UNRESOLVED and "cover found / PART_DONE" (b)
Yes, it is misleading as printed. After the loop the script prints `cover found: N unresolved K` and saves `PART_DONE`/`DONE` even when K > 0;
`pool024.py` then writes "FINAL -- all parts done". With K > 0 the part is **not** covered. In a trial of mine (level −2, seed 80, cap 120 s,
12 minutes, then stopped with the STOP file) it produced 58 cases and 7 UNRESOLVED φ — none of them from the cap, the bit search simply failed.
Evaluating the 58 cubes on the 7 stored φ (`t4_unresolved.py`): 1 was later covered by another case's cube, 6 were still open.
The information is not lost (the φ are in `unresolved`), but on resume they are blocked again and never retried by this script, and the status
does not show it.

### 4.4 What the merge/verify step must check (d)
1. **Merge, do not pass part files to `verifyB.py` as they are.** `verifyB.py` l. 39 does `levels[d['LEVEL']] = …`: several files of one level
   **overwrite** each other, only the last file is checked. With part files that gives `union_covers: False` (fail-safe) — or, if somebody
   "fixes" that by checking parts separately with the part constraint, a check of a subset. Concatenate all cases of a level first.
2. **Coverage from scratch, per level, on the merged cases only:** fresh 7-point model, FIX = f by both totalizers, **no part constraint, no
   blocking of unresolved φ, no resume mechanism**; block only the cubes; require UNSAT. That is exactly `covered()` in `verifyB.py`, so the plan is
   sound here provided item 1 is done. Do not use `status`, `PART_DONE`, "cover found" or SUMMARY.txt as evidence of anything.
3. **Treat every unresolved φ as open until shown otherwise.** If the coverage check is UNSAT, every unresolved φ is inside some verified cube
   (worth confirming directly by evaluating the cubes on each stored φ — no SAT — and reporting the count). If it is SAT, enumerate the models:
   each is an open φ that needs its own case (more bits, other Vn, or a split) — the level is **not proved** until the coverage check is UNSAT.
   An unresolved φ is not a counterexample and not a covered point.
4. **Re-check every kept case's chain** at the file's level with FIX = f, V = 25, second solver (verifyB does this), and check
   `d['LEVEL']`, U and V of every file against its name before merging. `cover024.py` takes cases from resume files **without** re-checking them
   and without checking that the file's level matches (l. 137–144); a wrong or stale resume file therefore injects unchecked cases into the output
   (demonstrated: a level 2 run given a level −2 file printed `resumed 56` and saved them as level 2 cases).
   Only the final re-check catches that. The JSON also records neither the part (k/P) nor U.
5. **FIX range over the whole possible range.** U = (0,1,3,4) has 10 fixed-edge slots, so FIX can a priori be −10..10. `verifyB.py` scans −6..6
   and the preflight in `run.sh` scans −4..3. I ran the full scan (`t4_fixrange.py`, V = 21 and 25, both solvers): feasible exactly for −2..2, so
   the five levels are the right ones — but the verify script should scan −10..10 itself and assert that the level files are exactly the feasible
   values (it currently asserts nothing).
6. **All five levels present, none empty**, each with `union_covers`, `each_needed`, `chain_all_ok` true, the control firing (or an explained
   slack, as in §2.4), and the direct checks at V = 11..17 (m = 4..10) with 0 violations. verifyB prints these per level but no overall verdict:
   add one, and make the script exit non-zero unless all hold.
7. **`defect.py` on the merged cover:** run it on the *kept* (verified) cases with `U3=0,1,3,4 SLOPE=3/2/4`, charges 1,1, both solvers. Its
   soundness argument (§3.2) does not depend on the shape; the one shape-dependent fact, "fixed-edge windows contain no D-point", holds for any
   one-block F.
8. Minor: a part file's `P` is not recorded, and `pool024.py` names files `L{f}_p{k}.json` for both the 8-part and the 16-part split of level 0.
   Harmless for soundness given item 2, but it means "all parts done" cannot be audited from the files.

---

## 5. Limits of this review
- The chain construction itself (step models, state bits, translation of a step along the arc) was taken over from the B3/B4 review; I did not
  re-derive it on paper, but my independent tables at another V and another arc position agree with the bundle's in all 147 cases I built.
- Statements "for every V" rest on the period argument; my direct exact maxima stop at V = 31 (T, T′) and V = 15 / 19 (T″, exhaustive / |D| ≤ 2).
- Gluing Lemma numerics: multi-piece shapes up to V = 15; see the note under the table for shapes that did not finish on this 2-core machine.
- Job 024: code read and the cap tested with stubs; one short real trial at level −2. I did not run the job or see its `res/` files.
- `gluing_sanity.json` (declared unsupported in CLAIMS) was not checked.

## 6. Wording fixes, collected
Items 1–4 (§1.4), 5–6 (§2.5), 7–10 (§3.4), and in §4: say "PART_DONE with K unresolved" instead of "cover found" when K > 0; in CLAIMS §3(b)
replace "because D-points are ≥ 3 from B's points" by "because D ∩ F_B = ∅ and fixed-edge windows equal F_B".
