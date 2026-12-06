# REPORT — cold review of the Universal Gluing / Run Theorem bundle (ug-review-2026-12-04.zip)

Referee: Claude Fable 5.1 (cold session; read only the bundle and the published addendum 17, `n4-blocks-and-gluing/`, cloned from GitHub).
All referee code and logs: `referee-UG-2026-12-04.zip` (`README-referee.md` there says what each script does). Everything is inside the transfer
relaxation, as in CLAIMS; the chirotope bridge (Lemma A1-OM) was not re-reviewed, as CLAIMS says.

## Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | **Lemma UG** (Universal Gluing, any partition, no distance hypothesis), hand proof | **CONFIRMED** — steps (i)–(iv) correct; all three "please check" points (a) (b) (c) verified on the code's clause sets; 49 multi-piece shapes (touching, interleaved, wrapping, reversed internal order, singles) at V = 9, 11, 13, 15 by an own encoder, no violation, the bound tight piece by piece |
| 2 | **Lemma 1** (one fan ≤ b, any twist, no relations), hand proof | **CONFIRMED** (the key identity "r1 of slot j = r0 of slot j+1" is literal; max = b at V = 9…21 for 49 twists) |
| 3a | **G2**: max_G S(0,1) ≤ 2b − 2, odd V ≥ 9 | **CONFIRMED** (sharp V = 9…19) |
| 3b | **G3**: max_G S(0,1,2) ≤ 2b − 1, odd V ≥ 9 | **CONFIRMED** (sharp V = 9…19) |
| 3c | **G4**: max_G S(0,1,2,3) ≤ 3b − 4, odd V ≥ 11 | **CONFIRMED** (sharp V = 9…19; holds at V = 9 too, see fix R1) |
| 3d | **G5**: max_G S(0,1,2,3,4) ≤ 3b − 3, odd V ≥ 11 | **CONFIRMED** (sharp V = 11…17; FIX range −3..3 verified over the full −12..12) |
| 4a | **Theorem R** (runs of length 1–5 at any spacing, piece by piece, increasing order) | **CONFIRMED** (follows from 1, 2, 3 and shift invariance for G, which I verified as an equality of clause sets) |
| 4b | **Corollary R1** (depth law for one run of k ≥ 3; table k*(b)) | **CONFIRMED WITH FIXES** — arithmetic right; the row b = 3 (V = 9) of the table is outside the theorem's hypothesis V ≥ 11 (needs G4 at V = 9, which is true but not among the stated theorems) |
| 4c | **Corollary R2** (several runs at any spacing + singles; examples) | **CONFIRMED WITH FIXES** — arithmetic right; the statement must name the ordering it is proved for (runs as pieces, remaining points as singleton pieces) |
| 4d | Novelty boundary (Theorem B of 12-01, unpublished) | **UNVERIFIABLE** here (not in the bundle); the logic "one run + far singles is not new, several runs at any spacing is" is consistent with what the bundle shows |
| 5 | §5 numerical sanity (`glue_test.py`, `p143a.jsonl`) | **CONFIRMED** (my values agree with every stored line) |

**Nothing refutes any claim.** Required fixes are small wording/range fixes (§5 below). The proofs are sound.

---

## 1. Lemma UG

### 1.1 The proof
- **(i) split** — exact: the slot set of a fan (`E.terms()`: j = u+2 … u−3, V − 4 edges) depends only on u and V, never on U or the ordering.
- **(ii) twist split** — exact, needs D_i ∩ A_i = ∅ only. Verified without a solver on 145 125 slot evaluations of 3000 random χ for 8 partitions
  (`t1_clauses.py` part E): slot_U(u, j)(χ) = slot_{A_i}(u, j)(χ^{D_i}) always.
- **(iii)** — every GP relation of G(A_i) (six-set ⊆ F_{A_i} ∪ {j, j+1}, pair meeting A_i) is in T(U) with the same j. On the code: the relation
  clause set of G(A_i) built alone is a **subset** of the relation clause set of T(U) for 8 partitions including touching (0,1,2 ∣ 3,4,5), interleaved
  (0,2,4 ∣ 1,3), wrapping (12,0,1 ∣ 2,3,4), reversed internal order (2,1,0 ∣ 3,4,5) and singles (part C). (The literals of a relation never depend on U
  or on the twist — `add_GP` calls `lit` with N = ().)
- **(iv)** — a point of the common pair s lies in both brackets of each of the three products, each of a, b, c, d in exactly one; so under any
  reorientation the three products all keep or all flip, and the forbidden pattern P1 = −P2 = P3 (what `add_GP` forbids, which is the sign form of the
  Grassmann–Plücker identity [sab][scd] − [sac][sbd] + [sad][sbc] = 0) is preserved. On the code: the GP clause set of G(A) is mapped to **itself** by
  the reorientation of every single point of Z_V and of 50 random point sets, for five shapes (part D); the (R) clause set is mapped to itself by **no**
  single point, which is why Lemma 17.5 needed its hypothesis and UG does not.

The lemma follows; it is Lemma 17.5 with the (R)-part removed, and the proof uses nothing else. The optional refinement (first piece may use
max_T(A_1)) is also correct: D_1 = ∅ and every relation of T(A_1) is in T(U).

### 1.2 The three "please check" points
- **(a) GP invariance** — yes, see (iv) above (`t1_clauses.py` part D, `logs/t1_clauses.json`).
- **(b) NOR=1 drops every (R) and nothing else** — yes. The package `tp.py` differs from the published `proof/blocks/tp.py` by exactly the four lines
  stated (DROP set, `import os`, the NOR line, the `if DROP and set(Q) & DROP: return` in `add_R`); `chaingen2.py`, `cover3b.py`, `verifyB.py` are
  byte-identical to the published ones (md5 e2a72b96…, 7574d5f4…, 33cd86e3…). With NOR=1 the clause set loses exactly 2·#R5 clauses, all of length 5,
  and the remaining set equals my encoder's G clause set, on six shapes (part A/B: e.g. 5-block V = 13: 60 812 → 60 000 clauses, 812 = 2·406 dropped).
  Also, with NOR unset the code's T clause set equals my encoder's T clause set on the same six shapes — so the two implementations agree exactly.
- **(c) shift invariance for G** — yes (`t7_shift.py`): under x ↦ x + t (t = 1, 5, 11, 12, 13, 10 incl. seam-crossing shifts), with var(S) ↦ σ(S)·var(S+t),
  σ = permutation sign of the shifted tuple (= −1 iff V−1 ∈ S for t = 1), the GP clause set of G(A) maps **exactly** onto that of G(A+t), and the slot
  literal 4-tuples (g, h, r0, r1 with twist) of A map exactly onto those of A+t, for the pair, 3-, 4- and 5-block. Maxima of rotated runs equal (e.g.
  5-block at V = 13: 12 at offsets 0, 3, 11, 12). So G2–G5 apply to runs placed anywhere, in cyclic increasing order.

### 1.3 Numerical attack (own encoder `refenc.py`, written from CLAIMS §0)
For each shape: U ordered piece by piece; max_T(U) over T(U); for each piece the **maximum over all χ ∈ T(U) of that piece's twisted sum** (the sharp
test — a value above max_G(piece) would refute UG); max_G(piece) alone. Exact values (`t2_glue.py`):

| V | pieces | max_T(U) | UG bound Σ max_G | each piece: twisted max over T(U) → max_G(piece) | |
|---|---|---|---|---|---|
| 9 | 0,1,2 ∣ 3,4,5 | 4 | 10 | 4 → 5, 5 → 5 | OK |
| 9 | 0,1 ∣ 2,3 | 4 | 8 | 4 → 4, 4 → 4 | OK |
| 9 | 0,1,2 ∣ 3,4 | 4 | 9 | 4 → 5, 4 → 4 | OK |
| 9 | 0,1 ∣ 2,3,4 | 4 | 9 | 4 → 4, 5 → 5 | OK |
| 9 | 0,2 ∣ 1,3 | 4 | 10 | 5 → 5, 5 → 5 | OK |
| 9 | 0,1 ∣ 3,4 | 5 | 8 | 4 → 4, 4 → 4 | OK |
| 9 | 8,0,1 ∣ 2,3 | 4 | 9 | 4 → 5, 4 → 4 | OK |
| 9 | 2,1,0 ∣ 3,4,5 | 4 | 10 | 4 → 5, 5 → 5 | OK |
| 9 | 0 ∣ 1,2,3 | 4 | 8 | 3 → 3, 5 → 5 | OK |
| 9 | 0,1,2 ∣ 3 | 4 | 8 | 4 → 5, 3 → 3 | OK |
| 9 | 0,1 ∣ 2,3 ∣ 4,5 | 4 | 12 | 4 → 4, 4 → 4, 4 → 4 | OK |
| 9 | 0,2,4 ∣ 1,3 | 4 | 11 | 6 → 6, 5 → 5 | OK |
| 9 | 0,1,2,3 ∣ 4,5 | 4 | 9 | 4 → 5, 4 → 4 | OK |
| 9 | 0,1,2,3,4 ∣ 5,6 | 4 | 9 | 4 → 5, 4 → 4 | OK |
| 11 | 0,1,2 ∣ 3,4,5 | 8 | 14 | 6 → 7, 7 → 7 | OK |
| 11 | 0,1 ∣ 2,3 | 7 | 12 | 6 → 6, 6 → 6 | OK |
| 11 | 0,1,2 ∣ 3,4 | 8 | 13 | 6 → 7, 6 → 6 | OK |
| 11 | 0,2 ∣ 1,3 | 7 | 14 | 7 → 7, 7 → 7 | OK |
| 11 | 0,2,4 ∣ 1,3 | 8 | 16 | 9 → 9, 7 → 7 | OK |
| 11 | 10,0,1 ∣ 2,3,4 | 8 | 14 | 6 → 7, 7 → 7 | OK |
| 11 | 2,1,0 ∣ 3,4,5 | 8 | 14 | 6 → 7, 7 → 7 | OK |
| 11 | 0 ∣ 1,2,3 | 7 | 11 | 4 → 4, 7 → 7 | OK |
| 11 | 0,1,2 ∣ 3 ∣ 4 | 8 | 15 | 6 → 7, 4 → 4, 4 → 4 | OK |
| 11 | 0,1 ∣ 2,3 ∣ 4,5 | 8 | 18 | 6 → 6, 6 → 6, 6 → 6 | OK |
| 11 | 0,1,2 ∣ 4,5,6 | 8 | 14 | 6 → 7, 7 → 7 | OK |
| 11 | 0,1,3 ∣ 2,4,5 | 8 | 18 | 8 → 9, 8 → 9 | OK |
| 11 | 0,1,2,3 ∣ 4,5,6 | 7 | 15 | 7 → 8, 7 → 7 | OK |
| 11 | 0,1,2 ∣ 3,4,5,6 | 7 | 15 | 6 → 7, 7 → 8 | OK |

Heavier shapes (`t2b_glue.py`): piece maxima exact; for U the refutation test is the single UNSAT call "S_U ≥ UG bound + 1 over T(U)"; the exact
max_T(U) was only run within a 90 s cap (where it did not finish, the proven upper bound at the cap is shown):

| V | pieces | max_T(U) | UG bound | S_U ≥ bound+1 | twisted max → max_G | |
|---|---|---|---|---|---|---|
| 11 | 0,1,2,3,4 ∣ 5,6 | ≤ 8 (cap) | 15 | UNSAT | 8 → 9, 6 → 6 | OK |
| 11 | 0,1,2 ∣ 3,4,5 ∣ 6,7 | ≤ 10 (cap) | 20 | UNSAT | 6 → 7, 7 → 7, 6 → 6 | OK |
| 11 | 0,1,2 ∣ 3,4,5 ∣ 6,7,8 | ≤ 11 (cap) | 21 | UNSAT | 6 → 7, 7 → 7, 7 → 7 | OK |
| 11 | 0,1,2,3,4 ∣ 5,6,7 ∣ 8,9,10 (U = Z_11) | ≤ 15 (cap) | 23 | UNSAT | 8 → 9, 7 → 7, 6 → 7 | OK |
| 13 | 0,1,2 ∣ 3,4,5 | ≤ 12 (cap; bundle: 11) | 18 | UNSAT | 8 → 9, 9 → 9 | OK |
| 13 | 0,2,4 ∣ 1,3 | 11 | 21 | UNSAT | 12 → 12, 9 → 9 | OK |
| 13 | 12,0,1 ∣ 2,3,4 | ≤ 12 (cap) | 18 | UNSAT | 8 → 9, 9 → 9 | OK |
| 13 | 0,1,2 ∣ 4,5,6 | 12 | 18 | UNSAT | 8 → 9, 9 → 9 | OK |
| 13 | 0,1 ∣ 2,3 ∣ 4,5 | ≤ 12 (cap) | 24 | UNSAT | 8 → 8, 8 → 8, 8 → 8 | OK |
| 13 | 0,1,2 ∣ 3,4,5 ∣ 6 | ≤ 14 (cap) | 23 | UNSAT | 8 → 9, 9 → 9, 5 → 5 | OK |
| 13 | 0,1,3 ∣ 2,4,5 | ≤ 12 (cap) | 24 | UNSAT | 11 → 12, 11 → 12 | OK |
| 13 | 0,1,2,3 ∣ 4,5,6 | ≤ 14 (cap) | 20 | UNSAT | 10 → 11, 9 → 9 | OK |
| 13 | 0,1,2,3,4 ∣ 5,6,7 | ≤ 16 (cap) | 21 | UNSAT | 11 → 12, 9 → 9 | OK |
| 13 | 0,1,2 ∣ 3,4,5 ∣ 6,7,8 | ≤ 19 (cap) | 27 | UNSAT | 8 → 9, 9 → 9, 9 → 9 | OK |
| 13 | 0,1,2,3,4 ∣ 5,6,7,8,9 | ≤ 21 (cap) | 24 | UNSAT | 11 → 12, 11 → 12 | OK |
| 15 | 0,1,2 ∣ 3,4,5 | ≤ 16 (cap) | 22 | UNSAT | 10 → 11, 11 → 11 | OK |
| 15 | 0,1,2 ∣ 4,5,6 | ≤ 16 (cap) | 22 | UNSAT | 10 → 11, 11 → 11 | OK |
| 15 | 0,2,4 ∣ 1,3 | 14 | 26 | UNSAT | 15 → 15, 11 → 11 | OK |
| 15 | 0,1 ∣ 2,3 ∣ 4,5 | ≤ 16 (cap) | 30 | UNSAT | 10 → 10, 10 → 10, 10 → 10 | OK |
| 15 | 0,1,2,3 ∣ 4,5,6 | ≤ 20 (cap) | 25 | UNSAT | 13 → 14, 11 → 11 | OK |
| 15 | 0,1,2,3,4 ∣ 5,6,7,8,9 | ≤ 30 (cap) | 30 | UNSAT | 14 → 15, 14 → 15 | OK |

Not finished (stopped by me for time): V = 15 (0,1,2,3,4 ∣ 5,6,7,8,9 ∣ 10,11,12) and V = 9 (0,1,2 ∣ 3,4,5 ∣ 6,7,8) = Z_9; no result for those in either direction.

Observations (data, not needed for the proof): every later piece reaches exactly its G maximum over T(U) in almost every touching/interleaved shape
(the bound is tight piece by piece), the first piece reaches only its T maximum (the "refinement" would gain 1 per shape for blocks), and max_T(U) is
far below the UG bound — the cross terms the lemma gives away are large at these V. My V = 11 and V = 13 values agree with every line of `p143a.jsonl`.

## 2. Lemma 1
Correct. r1(j) = [u−1, u, u+1, j+1] and r0(j+1) = [u−1, u, u+1, j+1] are the same ordered tuple, hence the same twisted literal (checked literally in
the encoder for every j, every V = 9…21, 7 twists each: `t8_single.py`); slot(u, j) = +1 needs it negative and slot(u, j+1) = +1 needs it positive, so no
two consecutive slots are both +1 (nor both −1). The V − 4 slots of a fan form a path (slot u−3 and slot u+2 are not adjacent: their shared bracket
would be r1(u−3) = [u−1,u,u+1,u−2] vs r0(u+2) = [u−1,u,u+1,u+2], different), and a path of V − 4 (odd) positions holds at most (V − 3)/2 = b pairwise
non-adjacent +1's; S ≤ #(+1) ≤ b. Exact max = b and "two consecutive equal non-zero slots" UNSAT for all 49 (V, twist) instances. G(single) has no
relations at all (a window of a single fan has 5 points, a GP relation needs 6), so g(1) = b is the G maximum too (exact: 4, 5, 6 at V = 11, 13, 15).

## 3. G2–G5

### 3.1 Reruns
The README's four `verifyB.py` commands with NOR=1 rerun unchanged (`rerun/`): the outputs are **identical to `verify_G2…G5.json`** in every field but
`sec` (FIX ranges with 2 solvers × 2 label sizes; union covers; kept 1 / 1+2+2 / 1+2+2+20+2 / 2+14+16+16+16+34+2, each needed; every chain OK at 25
labels with Glucose 4; control: G2 fires; G3 at levels 0, 1; G4 at −1..2; G5 at 1, 2; direct checks 4 / 20 / 108 / 400, 0 violations; 0.1 s, 0.2 s, 2.6 s, 72 s).
The direct checks do build G instances: `tp.build(Vr, U, 'transfer')` under NOR=1 has DROP = all points, so `add_R` adds nothing (and part A/B of
`t1_clauses.py` shows that clause set is exactly my G clause set).

### 3.2 Independent recomputation
- **Exact G maxima, full instances, no cover** (`t4_gmax.py`, own encoder, CaDiCaL): pair 4, 6, 8, 10, 12, 14 = 2b − 2 at V = 9, 11, 13, 15, 17, 19;
  3-block 5, 7, 9, 11, 13, 15 = 2b − 1; 4-block 5, 8, 11, 14, 17, 20 = 3b − 4 (V = 9 … 19, so also at V = 9); 5-block 5, 9, 12, 15, 18 at V = 9, 11, 13,
  15, 17 (= 3b − 3 from V = 11 on; at V = 9 it is 5 < 6). All bounds sharp, none exceeded. T maxima for comparison: 5-block 11, 14 (= 3b − 4) and 6-block
  11, 15 (= 4b − 9) at V = 13, 15, as stated.
- **FIX range over the full range** (`t5_fix.py`, two totalizers, CaDiCaL + Glucose 4 + MiniSat, V = 21 and 25): feasible FIX = {0} (pair, 0 fixed slots),
  −1..1 (3-block, 2 slots), −2..2 (4-block, 6 slots), **−3..3 (5-block, 12 slots, scanned −12..12)**. Solver-free (`t9_cover.py`): the FIX histograms are
  G3: 4/24/4 of 32 sign vectors (all 32 satisfy — no GP relation fits in 5 points), G4: 6/696/2436/696/6 of the 3840 (of 32 768) that satisfy GP inside F.
- **Coverage of the kept cases** (`t9_cover.py`): by enumeration for G2/G3/G4 (every satisfying φ with FIX = f contains a kept cube) and by SAT with two
  solvers at V = 21, 25 for G5 (FIX = f ∧ no kept cube is UNSAT at every level) — all covered.
- **Chain tables rebuilt** (`t3_chain.py`): with my encoder I rebuilt L, R, W for **every case in the cover files** (1 + 6 + 38 + 532 found cases) at
  V = 21 **and** V = 19 with CaDiCaL and compared them entry by entry with `chaingen2.tables` — **all equal**; my own max-plus period check (period 2 or 4,
  INC = 2 or 6, both parities of the start) passes for every case against the target, and the "target − 1" control fails for 1 / 5 / 37 / 101 cases
  (G5: 101 of 532, consistent with the kept-case counts 13 + 30 that fire in verifyB).
- Target constants check: G2 m − 1 = V − 5 = 2b − 2; G3 m + 1 = V − 4 = 2b − 1; G4 (3m + 1)/2 = (3V − 17)/2 = 3b − 4; G5 3m/2 + 3 = (3V − 15)/2 = 3b − 3;
  the chain start n0 = 4 or 5 (parity of m) means m ≥ 4, i.e. V ≥ 9, 9, 11, 11 for the four shapes — exactly the stated ranges.

## 4. The assembly (§4)
- **Savings**: s(1..5) = 0, 2, b+1, b+4, 2b+3 — correct (`t6_margins.py`). Every k ≥ 3 splits into parts 3, 4, 5 (checked k ≤ 1999; it is the Frobenius fact for {3, 4, 5}).
- **Theorem R**: UG (no spacing condition) → each piece's G maximum in its increasing order → shift to 0 (verified for G, §1.2(c)) → G2–G5 / Lemma 1.
  Correct for every odd V ≥ 11 (V ≥ 9 if no piece has length 4 or 5). **No condition on k relative to V is needed**: the pieces have length ≤ 5 and
  their own fixed blocks (≤ 7 points) sit inside Z_V for V ≥ 11; U may even be all of Z_V (tested numerically: U = Z_11 as 5+3+3, UNSAT above the bound).
  The "k ≤ V − 2" remark in CLAIMS can be dropped.
- **Corollary R1**: the k*(b) table **4, 5, 5, 5, 8, 10, 10, 16, 33, 81, 801** for b = 3, 4, 5, 6, 8, 10, 12, 20, 40, 100, 1000 is reproduced exactly by my
  own dynamic programme over partitions into 3/4/5; k(2b+3)/5 ≥ k(k−1)/2 ⇔ k ≤ (4b+11)/5 is right, and k* = ⌊(4b+11)/5⌋ or one/two less in the table
  (because k* must be a multiple of 5 to use only 5-parts). **But the row b = 3 (V = 9) is not covered by Theorem R as stated** (V ≥ 11): k = 4 at V = 9 needs
  G4 at V = 9. It is true (exact max_G(0,1,2,3) = 5 = 3b − 4 at V = 9, my `t4_gmax`), but it is a finite check outside the four theorems.
  Also: Theorem R allows parts 1 and 2, R1 as written only 3/4/5; allowing all parts gives k*(6) = 6 (6 = 5 + 1: 2b + 3 = 15 ≥ 15) and leaves the other
  rows unchanged (`t6b_margins_variants.py`).
- "Without G5 the range is ≈ 2b/3": true **with singles allowed** (parts 1, 3, 4: 13, 27, 67, 667 at b = 20, 40, 100, 1000 — `t6b`). The bundle's own
  `p145_margins.txt` "pieces (3, 4)" block shows k = 3..4 for every b because that script forbids singles (5 is unrepresentable), so the log does not
  support the sentence; and the `margins.py` shipped in `code/` is not the script that produced `p145_margins.txt` (different b list and output format).
- **Corollary R2**: the bound hb − 2p₂ − (b+1)p₃ − (b+4)p₄ − (2b+3)p₅ follows from Theorem R with the runs as pieces and every other point of U as a
  singleton piece; the examples check: two 3-runs 2(b+1) ≥ 15 ⇔ b ≥ 7 (V ≥ 17); 3-run + 2-run b + 3 ≥ 10 ⇔ b ≥ 7; 5-runs h ≤ (4b+11)/5; 6-run bound
  4b − 2 = f_b(6) − (2b − 13), 7-run 5b − 5 = f_b(7) − (2b − 16), 10-run 6b − 6 = f_b(10) − (4b − 39). **The statement must say which ordering**: S_U in the
  relaxation depends on the ordering, and what is proved is the bound for U ordered piece by piece (each run in increasing order, the remaining points as
  singleton pieces, pieces in any order). As written ("for any U of size h containing disjoint runs … S_U ≤ …") it reads as ordering-free.
- Novelty boundary: Theorem B (12-01) is not in the bundle; I cannot check its statement or range. Nothing in this bundle contradicts the stated boundary.

## 5. Fixes

**Required**
1. **Corollary R1 / table**: either drop b = 3 from the k*(b) table (at V = 9 only k = 3 is covered by the theorems — and that is trivial, f_3(3) = 6 > 5),
   or add the finite statement "max_G(0,1,2,3) = 5 = 3b − 4 at V = 9 (exact computation)" and extend Theorem R's 4-pieces to V ≥ 9. State in R1 that V ≥ 11.
2. **Corollary R2**: state the ordering (runs as pieces in increasing order, the rest singleton pieces, piece by piece in any order), as Theorem R does.
3. **`margins.py` / `p145_margins.txt`**: ship the script that produced the log (or regenerate the log with the shipped script), and either compute the
   "without G5" line with singles allowed (parts 1, 3, 4) or reword it; as shipped the log's (3, 4) block contradicts the "≈ 2b/3" sentence.

**Optional**
4. R1 may allow parts 1 and 2 (Theorem R already does): k*(6) becomes 6; nothing else changes in the table.
5. Drop the "k ≤ V − 2" remark; no condition on k is needed beyond V ≥ 11 (V ≥ 9 for parts ≤ 3).
6. G4 (and, with value 5 ≤ 3b − 3, G5) hold at V = 9 as exact computations; worth a footnote if V = 9 matters anywhere.
7. In §1(c) of CLAIMS the shift is described as "var ↦ −var on the 4-sets containing V − 1"; more precisely var(S) ↦ σ(S)·var(S + 1) with σ(S) = −1 iff
   V − 1 ∈ S (relabel and sign). The published Lemma 17.4 has the same shorthand.
8. The first-piece refinement (max_T(A_1)) gains exactly 1 for a first block in every touching shape I ran (6 → 7 etc.); harmless to keep as a remark.

## 6. Not done / limits
- Exact max_T(U) for the heavier shapes at V = 13, 15 was capped at 90 s (the refutation test itself — UNSAT one above the UG bound — always finished).
- No DRAT certificates; the chain evidence is two independent implementations (mine and the bundle's) agreeing on every table at 19, 21 and 25 labels
  with CaDiCaL and Glucose, and the direct exact maxima on full G instances V ≤ 17 (5-block) / 19 (others).
- Theorem B and the chirotope bridge were not reviewed (not in the bundle).
