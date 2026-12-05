# n = 4: blocks of 3 and 4 consecutive vertices lose b − 1, and losses of far-apart blocks add up (2026-12-04)

Seventeenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the topological
degree*, arXiv:2611.34336 (v1), and arXiv:2610.29808 (v2); cyclic polytopes C(V,4). Notation as in the earlier addenda:
b = ⌊(V−3)/2⌋, f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); (R), GP, uniform chirotopes and Lemma A1-OM (eleventh addendum);
the transfer relaxation, its max-plus chain and the levelled cover ([n4-pair-and-single/](../n4-pair-and-single/README.md),
[n4-two-pairs-gap2/](../n4-two-pairs-gap2/README.md), [n4-two-pairs-gap1/](../n4-two-pairs-gap1/README.md)).
New results are numbered by addendum. Found with Claude. Everything below was checked in two independent cold reviews before
publication (`referee/blocks/`, `referee/gluing/`); where the reviews asked for changes, they are applied. Not peer-reviewed.

**In one paragraph.** Up to now every shape we could prove lost a *fixed* number of units against the depth law. Here, for the first
time, the loss **grows with V**. A block of three consecutive vertices loses exactly b − 1 units at every odd V ≥ 9, and a block
of four consecutive vertices also loses exactly b − 1 at every odd V ≥ 11 (Theorems 17.1, 17.2). Both bounds are the exact maxima of
the relaxation: they are attained at every odd V tested (9 to 37 and 11 to 45). Second, a short hand argument (the Gluing Lemma
17.5) shows that when a set splits into pieces that are far apart (at least 3 apart), its slot sum is at most the sum of what each
piece can do on its own in a slightly weaker family. For blocks that weaker family costs only one unit per block (Theorems 17.7, 17.8).
So **the losses of far-apart blocks add up**: two far 3-blocks lose at least 2b − 13 units, and the depth law holds for them at every
odd V ≥ 17 (Corollary 17.9). This is the upper half of the "slope rule" we found by computer earlier today, proved for shapes made of
3- and 4-blocks.

## 1. Setting and the transfer family

Odd V, points Z_V, b = (V − 3)/2. For a set U ⊂ Z_V with an ordering, N_u = the points of U before u. Fan u has the slots (u, j) on
the edges (j, j + 1) with j, j + 1 ∉ {u − 1, u, u + 1} (j = u + 2, …, u − 3; V − 4 slots per fan). A slot reads the brackets of
{u − 1, u, u + 1, j, j + 1}, each multiplied by (−1)^{|T ∩ N_u|} (the twist); S_U(χ) = Σ_u Σ_j slot(u, j), as in the thirteenth to
sixteenth addenda (`proof/blocks/tp.py`, `E.slot`, `E.terms`). Fan side +1.
**Fixed block** F_U = {u − 1, u, u + 1 : u ∈ U}; **window** of an edge j: F_U ∪ {j, j + 1}.
**Transfer family T(U):** the five-term relations (R) on five-sets meeting U and the three-term GP relations whose pair meets U,
each only if it lies inside some window. Uniform chirotopes with (R) satisfy T(U).
**Weaker family T′(A):** the same GP relations (pair meeting A, inside a window F_A ∪ {j, j + 1}), but (R) only on five-sets inside F_A
that meet A.
**Reorientation** of a set D: χ^D(T) = (−1)^{|T ∩ D|} χ(T).

## 2. Blocks lose b − 1

**Theorem 17.1 (3-block).** U = (0, 1, 2) in this order, F = {V−1, 0, 1, 2, 3}. For every odd V ≥ 9, every sign function χ satisfying
T(U) has S_U(χ) ≤ V − 5 = 2b − 2 = f_b(3) − (b − 1).

**Theorem 17.2 (4-block).** U = (0, 1, 2, 3) in this order, F = {V−1, …, 4}. For every odd V ≥ 11, every χ satisfying T(U) has
S_U(χ) ≤ 3b − 5 = f_b(4) − (b − 1).

In both, χ ↦ −χ gives the same bound for −S_U. Both bounds are attained in the relaxation at every odd V tested (17.1: V = 9, …, 37;
17.2: V = 11, …, 45; found by the referee's direct attack).

**Corollary 17.3.** The same bounds hold for uniform chirotopes with (R) in this ordering (they satisfy T(U)), and with Lemma A1-OM
for |S_χ(U)| as in the earlier addenda. This reduction is that of the thirteenth to sixteenth addenda and was not re-reviewed with this
addendum.

**Proof (computer-assisted; the scheme of the fifteenth and sixteenth addenda).** Split S = FIX + ARC, FIX = the slots on edges
with both ends in F (2 slots for the 3-block, 6 for the 4-block), ARC = the rest; m = number of free points (m = V − 5, resp. V − 6).
- *Fixed model.* The relations inside F allow exactly FIX ∈ {−1, 0, 1} (3-block) and FIX ∈ {−2, …, 2} (4-block). Checked with CaDiCaL
  and Glucose 4 at 21 and 25 labels, and by the referee without a SAT solver: of the 2^5 (resp. 2^15) sign vectors on the fixed 4-sets,
  30 (resp. 3,120) satisfy the relations inside F, with FIX histogram 3 / 24 / 3 (resp. 3 / 488 / 2138 / 488 / 3).
- *Levelled cover.* For each level f, a list of cases (a cube of fixed brackets plus state bits carried along the arc) such that every
  sign vector on F with FIX = f contains one of the cubes, and for each case a max-plus chain whose period check proves
  ARC ≤ target(m) − f for every m of the right parity: target = m (3-block, every even m ≥ 4) and target = (3m − 1)/2 (4-block, every
  odd m ≥ 5).
- *Assembly.* S = f + ARC ≤ target(m) in every case of every level. ∎

Cases kept after minimisation (each one needed): 3-block 9 = 1 + 6 + 2 (levels −1, 0, 1; 11 found); 4-block 55 = 1 + 3 + 23 + 25 + 3
(levels −2, …, 2; 109 found). They are in `proof/blocks/cases/` and are re-checked by `proof/blocks/verifyB.py`.

## 3. Gluing

**Lemma 17.4 (shift invariance).** The map x ↦ x + 1 on Z_V carries T(A), T′(A) and S_A to T(A + 1), T′(A + 1) and S_{A+1}, after
reorienting the one point that crosses the label seam. Hence max_{T′} S_A and max_T S_A depend on A only up to rotation.
*Proof.* (R), GP and the slots are all written through the alternating sign function on tuples reduced mod V. In the sorted-label
variables the shift is var ↦ −var on the 4-sets containing V − 1, which is a bijection of sign vectors. ∎ (The referee also checked
equality of the clause sets for three shapes, one of them wrapping the seam, and equality of the maxima for five rotated blocks.)

**Lemma 17.5 (Gluing Lemma).** Let U = A_1 ∪ … ∪ A_k with A_j ∩ F_{A_i} = ∅ for all j < i (for example: points of different pieces at
least 3 apart, so the fixed blocks are disjoint). Order U piece by piece (all of A_1, then A_2, …), each piece in some internal order.
Then for every χ satisfying T(U):
  S_U(χ) ≤ Σ_i max over T′(A_i) of S_{A_i} (with A_i's internal order).
*Proof.* (i) The sum splits exactly by pieces; the twist of u ∈ A_i is N_u = D_i ∪ (points of A_i before u), D_i = A_1 ∪ … ∪ A_{i−1}.
(ii) The extra twist by D_i multiplies each bracket by (−1)^{|T ∩ D_i|}, so the i-th part is S_{A_i}(χ^{D_i}).
(iii) χ satisfies T(U), so it satisfies T′(A_i): every relation of T′(A_i) is a relation of T(U).
(iv) T′(A_i) is invariant under reorienting points outside F_{A_i}. A three-term GP relation with common pair s and further points
a < b < c < d is the condition on [s a b][s c d], [s a c][s b d], [s a d][s b c]; a point of s lies in both brackets of every product
(no product changes sign), and each of a, b, c, d lies in exactly one bracket of every product (all three products flip together), so
the relation is preserved. The (R) relations of T′(A_i) lie inside F_{A_i}, which contains no point of D_i. So χ^{D_i} satisfies
T′(A_i). Summing over i proves the lemma. ∎

**Lemma 17.6 (sharper gluing).** The same holds with T″(A_i; D_i) in place of T′(A_i), where T″(A; D) is T(A) without the (R) relations
on five-sets that contain a point of D (D ∩ F_A = ∅). Same proof: GP is invariant under every reorientation, and the remaining (R) avoid D.
(T′(A) ⊆ T″(A; D) ⊆ T(A), so this bound is never worse. It is not needed for blocks, see §5, but it will be needed for the gap-1 shape.)

**Theorem 17.7 (3-block in T′).** For every odd V ≥ 9: max over T′((0, 1, 2)) of S ≤ V − 4 = 2b − 1.
**Theorem 17.8 (4-block in T′).** For every odd V ≥ 11: max over T′((0, 1, 2, 3)) of S ≤ 3b − 4.
Both are one more than Theorems 17.1, 17.2 and are sharp (exact maxima, referee's own encoder: V = 9, …, 31 and V = 11, …, 31). Same proof
scheme as §2, run in the family T′ (`proof/gluing/`, environment switch RINF=1): 4 cases (levels −1, 0, 1) and 13 cases (levels −2, …, 2).

**Corollary 17.9 (far blocks add up).** Let U be a union of k₃ blocks of three consecutive vertices and k₄ blocks of four, with points of
different blocks at least 3 apart, ordered block by block, each block in increasing cyclic order. Then for every odd V ≥ 9 (V ≥ 11 if
there is a 4-block) and every
χ satisfying T(U):
  S_U(χ) ≤ k₃ (2b − 1) + k₄ (3b − 4).
*Proof.* Lemma 17.5, then Lemma 17.4 to move each block to 0, then Theorems 17.7 and 17.8. ∎
Examples: two far 3-blocks (h = 6): S ≤ 4b − 2 = f_b(6) − (2b − 13), so the depth law holds for them at every odd V ≥ 17 and the loss grows
like 2b. A 3-block and a far 4-block (h = 7): S ≤ 5b − 5 = f_b(7) − (2b − 16), V ≥ 19. Two far 4-blocks (h = 8): S ≤ 6b − 8 = f_b(8) − (2b − 20),
V ≥ 23. For chirotopes, the reduction of Corollary 17.3 applies in the same way (not re-reviewed). Not claimed: sharpness of 17.9 (at small V
it is far from the true maximum, e.g. 18 against 12 for two 3-blocks at V = 13); internal orders other than increasing for a block (they
gave the same maxima in every test, but are not proved).

## 4. Checks

| Check | Result |
|---|---|
| `proof/blocks/verifyB.py` on the 3-block cover (rerun for this release, `logs/verify_B3.*`) | FIX range −1..1 (2 solvers × 2 label sizes); every level covered; 9 kept cases, each needed; every chain re-checked at 25 labels with Glucose 4; control "target − 1" fails at every level; 36 direct real-instance checks (V = 11, …, 17), 0 violations |
| the same on the 4-block cover (`logs/verify_B4.*`) | FIX range −2..2; 55 kept cases, each needed; chains OK; control fails at levels −1, 0, 1, 2 (level −2 is one trivial case with room to spare); 220 direct checks, 0 violations |
| `proof/gluing/verifyB.py` with RINF=1 (Theorems 17.7, 17.8; `rel_T3.json`, `rel_T4.json`, stored `verify_T3.*`, `verify_T4.*`) | identical: all levels covered, cases needed, chains OK at 25 labels with Glucose 4; 16 and 52 direct T′ instances, 0 violations |
| **review 1 (`referee/blocks/`)**: own encoder (relations as predicates, tested on 34,200 real-configuration instances), own totalizer, CryptoMiniSat and MiniSat; all chain tables rebuilt; coverage by enumeration without a solver; label independence (41 = 25 labels); direct attack on the full instance with no cubes | **both theorems CONFIRMED, no error**; every table equal entry by entry; no counterexample at any odd V = 9, …, 37 (3-block) and 11, …, 45 (4-block), the bound attained at each |
| **review 2 (`referee/gluing/`)**: the Gluing Lemma line by line; GP invariance and the twist convention tested on the code's clause sets; 20 multi-piece shapes at V = 9, …, 15 by an own encoder; T′ tables rebuilt with MiniSat at other label sizes and arc positions; exact T′ maxima V ≤ 31 | **Gluing Lemma CONFIRMED with fixes** (the shift-invariance Lemma 17.4 added, pieces in cyclic order, slot range made exact — all applied above); **Theorems 17.7, 17.8 CONFIRMED** (sharp V ≤ 31); **Lemma 17.6 CONFIRMED** |

The evidence is two independent implementations that agree in every case, four solvers (CaDiCaL 1.9.5, Glucose 4, CryptoMiniSat,
MiniSat 2.2) and a solver-free check of the fixed models; there are no DRAT certificates yet for the chain lemmas.

## 5. The defect chain, and a withdrawn remark

`proof/defect/defect.py` bounds the slot sum of a block in T″(B; D) for every set D of arc points and every V at once, by one max-plus
check per case: each point of D is charged once on each side, and the chain uses the entrywise maximum of the normal and the relaxed
step tables. With charges (1, 1) it passes on all 11 cases of the 3-block and all 109 of the 4-block (CaDiCaL at 25 labels, Glucose 4 at 25
and 29), so max_{T″}(block; D) ≤ base + 2|D|. Review 2 confirmed the method (charging, distributivity, end vectors; every table reproduced
by an independent encoder; 2,230 direct instances exhaustive in D at small V, 0 violations). **For blocks this bound adds nothing:**
T′(B) ⊆ T″(B; D) gives max_{T″} ≤ base + 1 by Theorems 17.7, 17.8. The tool is published because the gap-1 shape will need it. With
charges (0, 0) it fails (that statement is false: base + 1 occurs); with (1, 0) or (0, 1) the chain fails although the statements are true,
so "the chain needs both charges".
An earlier internal remark that blocks cost nothing in T″ is **false** for the 4-block (max_{T″}((0,1,2,3); {6, 7}) = 8 against 7 at V = 11;
also at V = 13, 15) and is withdrawn; it was never published.

## 6. Observations (not part of the proofs, not reviewed)

- Where the growth comes from: on these shapes the relations (R) add nothing to the bare sign patterns; the whole loss beyond the
  patterns comes from three-term GP relations, and the GP relations inside one window already give the exact maxima. That is why a
  chain along the arc sees the growth (`proof/mechanism/`).
- Slope rule (computer data, 27 of 27 shapes at V = 19): for a shape U split into segments (consecutive points at most 2 apart), the
  maximum grows like c(U)·b with c(U) = h − Σ_seg ⌊a(seg)/2⌋, a = number of adjacencies in the segment. Theorems 17.1, 17.2 prove the
  segment values for a = 2, 3, and Corollary 17.9 their additivity for blocks.
- Bihan's constant: none of this goes beyond cyclic polytopes and the depth-law programme.

## 7. What remains open

- The gap-1 shape {0, 1, 3, 4}: its loss b − 2 grows too; a levelled cover of the same kind is running. With Lemma 17.6 and the defect
  chain it would join Corollary 17.9.
- The 5-block and longer segments (each one a finite computation of this kind; a uniform argument over all lengths is missing).
- Interactions between close pieces (the cross terms −h_i h_j of the depth law), which gluing does not touch and which matter at h ~ b.
- Certificates (DRAT) for the chain lemmas.

## 8. Files

- `proof/blocks/` — `tp.py` (encoder of the transfer relaxation), `chaingen2.py` (models, exact FIX = f by two totalizers, tables,
  max-plus chain), `cover3b.py` (the levelled cover search), `verifyB.py` (the proof check: FIX range, coverage, minimisation, chains with
  a second solver, control, direct checks); `cases/` (`res_c0_L*.json` 3-block, `b4_c0_L*.json` 4-block); `logs/` (search logs,
  `verify_B3.*`, `verify_B4.*` from this release and `verify_B4_c0.*` from before the review, pre-registrations `prereg6_P131.txt`).
- `proof/gluing/` — the same scripts with the RINF switch for T′ (`tp.py` differs from the base in four lines), the covers `t3_L*.json`,
  `t4_L*.json`, their search logs, `verify_T3.*`, `verify_T4.*` (as reviewed) and `rel_T3.json`, `rel_T4.json` (rerun for this release),
  `tpmax.py` (exact maxima; `PYTHONPATH=. python3 tpmax.py V 0,1,2`, prefix `RINF=1` for T′).
- `proof/defect/` — `defect.py`, `twisted2.py` (direct T″ maxima; `PYTHONPATH=. python3 twisted2.py …`), `tp.py` with the DROP set, the
  case files, stored outputs `def_B3_*`, `def_B4_*` (k0 = the older one-charge version), `rel_def_B3_1,1.json` (rerun), `p139a.jsonl`
  (data, made with mode `alone noRA`).
- `proof/mechanism/` — `fam.py`, `gpcore.py` and their outputs (§6).
- `referee/blocks/`, `referee/gluing/` — the prompts as submitted, the reports, the referees' own encoders and scripts with all logs.
- Needs `python-sat`. Run from the folder named:
  ```
  proof/blocks:  U3=0,1,2   SLOPE=1/1/0 python3 -I verifyB.py out.json cases/res_c0_L-1.json cases/res_c0_L0.json cases/res_c0_L1.json
                 U3=0,1,2,3 SLOPE=3/2/0 python3 -I verifyB.py out.json cases/b4_c0_L-2.json cases/b4_c0_L-1.json cases/b4_c0_L0.json cases/b4_c0_L1.json cases/b4_c0_L2.json
                 U3=0,1,2 SLOPE=1/1/0 python3 -I cover3b.py out_L0.json 21 0 1          # the case search, one level
  proof/gluing:  RINF=1 U3=0,1,2   SLOPE=1/1/1 python3 -I verifyB.py out.json t3_L-1.json t3_L0.json t3_L1.json
                 RINF=1 U3=0,1,2,3 SLOPE=3/2/1 python3 -I verifyB.py out.json t4_L-2.json t4_L-1.json t4_L0.json t4_L1.json t4_L2.json
  proof/defect:  U3=0,1,2   SLOPE=1/1/0 python3 -I defect.py out.json 1,1 res_c0_L-1.json res_c0_L0.json res_c0_L1.json
                 U3=0,1,2,3 SLOPE=3/2/0 python3 -I defect.py out.json 1,1 b4_c0_L-2.json b4_c0_L-1.json b4_c0_L0.json b4_c0_L1.json b4_c0_L2.json
  ```
