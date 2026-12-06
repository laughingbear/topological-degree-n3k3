# n = 4: Universal Gluing and the Run Theorem — the depth law for unions of runs at any spacing (2026-12-04/05)

Eighteenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the topological
degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3), cyclic polytopes C(V,4), odd V. Notation as in the earlier
addenda: b = (V−3)/2, depth law f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); Lemma M and slots
([n4-adjacent-pairs/](../n4-adjacent-pairs/README.md)); the transfer family T(U), the Gluing Lemma 17.5, the
shift-invariance Lemma 17.4, Theorems 17.1/17.2 (B3/B4) and the levelled-cover + max-plus chain method
([n4-blocks-and-gluing/](../n4-blocks-and-gluing/README.md), seventeenth addendum).
Found with Claude. Everything below was checked in a cold review in a fresh session before publication (`referee/`,
verdicts CONFIRMED / CONFIRMED WITH FIXES, nothing refuted); the fixed text is used throughout. Not peer-reviewed.

**In one paragraph.** The Gluing Lemma of the seventeenth addendum splits a bound for U into bounds for its pieces, but
needs the pieces far apart from each other's fixed blocks. Here we remove every distance hypothesis: ordering U piece by
piece, the total is at most the sum of the pieces' maxima in the *GP-only* family G (Lemma 18.1, Universal Gluing) — the
price of universality is dropping every (R). Four finite theorems in G (Theorems 18.3–18.6: the pair and the runs of 3, 4, 5
consecutive points, by the reviewed levelled-cover + chain machinery with every (R) removed) and a three-line hand lemma
for a single fan (Lemma 18.2) then give the **Run Theorem** (18.7): for U partitioned into runs of length 1–5, placed
anywhere — touching, interleaved, any gaps — S_U ≤ hb − Σ savings, with savings 0, 2, b+1, b+4, 2b+3 per run of length
1, 2, 3, 4, 5. Consequences: the depth law holds for every single run of k consecutive vertices up to k ≈ 0.8b
(Corollary 18.8), and for any U whose runs save at least h(h−1)/2 (Corollary 18.9) — e.g. two 3-runs at any gap for
every odd V ≥ 17. The limitation is the range: h ≈ 0.8b, short of h = b.

## 0. Definitions

Points Z_V, V odd. U ⊂ Z_V with an ordering; N_u = the points of U listed before u. The fan of u has slots (u, j),
j = u+2, …, u−3 (V − 4 slots), each a ±1/0 value read from four brackets twisted by (−1)^{|T ∩ N_u|} (Lemma M, side +1;
`code/tp.py`, `Enc.slot`). S_U(χ) = Σ_{u∈U} Σ_j slot(u, j). F_A = {a−1, a, a+1 : a ∈ A}; a window of edge j for A is
F_A ∪ {j, j+1}.

- **T(U)** (transfer family, as in addendum 17): (R) on the 5-sets meeting U and the three-term GP relations with the
  common pair meeting U, each inside some window of U.
- **G(A)** (GP-only family): the three-term GP relations with the common pair meeting A, inside some window of A —
  and **no (R) at all**. In code: `tp.py` with env `NOR=1`.
- A **run** of length k: a set of k cyclically consecutive points, taken in increasing order.
- Reorientation of D: χ^D(T) = (−1)^{|T∩D|} χ(T).

## 1. Lemma 18.1 (Universal Gluing; by hand)

Let U = A_1 ⊔ … ⊔ A_k be ANY partition (pieces may touch or interleave), and order U piece by piece (all of A_1, then
A_2, …; any internal order). Then for every χ satisfying T(U):

  S_U(χ) ≤ Σ_i max over G(A_i) of S_{A_i},

each S_{A_i} taken in A_i's internal order, A_i alone.

*Proof.* (i) S_U = Σ_i Σ_{u∈A_i} (slots of u); the twist of u ∈ A_i is N_u = D_i ⊔ (points of A_i before u) with
D_i = A_1 ∪ … ∪ A_{i−1}. (ii) The twist factor splits as (−1)^{|T∩D_i|}·(−1)^{|T∩(A_i before u)|}, so the i-th part equals
S_{A_i}(χ^{D_i}) (this needs only D_i ∩ A_i = ∅). (iii) Every relation of G(A_i) is a relation of T(U): its pair meets
A_i ⊆ U and its six points lie in F_{A_i} ∪ {j, j+1} ⊆ F_U ∪ {j, j+1}. (iv) G(A_i) is invariant under every reorientation:
in a three-term GP relation with common pair s and other points a < b < c < d, the three products [sab][scd], [sac][sbd],
[sad][sbc] either all keep their sign (a reoriented point of s lies in both brackets of each product) or all flip (a
reoriented point among a, b, c, d lies in exactly one bracket of each product); the encoded relation ("not all three
products have the same sign") is preserved. So χ^{D_i} satisfies G(A_i) and S_{A_i}(χ^{D_i}) ≤ max_{G(A_i)} S_{A_i}.
Sum over i. ∎

This is the proof of Lemma 17.5 with step (iv) for GP alone; Lemma 17.5 needed its distance hypothesis only because it
kept (R) inside F_{A_i}. Remark (not used below): the first piece is untwisted, so its maximum may be taken over the
stronger family T(A_1).

The shift-invariance Lemma 17.4 holds for G by the same proof (the GP clause sets map to themselves under
var(S) ↦ σ(S)·var(S+1), where σ(S) is the sign of re-sorting S+1; verified as clause-set equality in the review), so the
G maxima below apply to runs placed anywhere on the circle.

## 2. Lemma 18.2 (one fan; by hand)

For any fan u, any twist, and NO relations: Σ_j slot(u, j) ≤ b.

*Proof.* slot(u, j) = +1 forces the twisted bracket [u−1, u, u+1, j+1] < 0, while slot(u, j+1) = +1 forces the same
twisted bracket > 0 — so two consecutive slots are never both +1 (likewise never both −1). Among V − 4 (an odd number of)
slots, at most (V − 3)/2 = b values +1 with no two consecutive. ∎ Checked exhaustively: the maximum equals b at
V = 9…21 in both twists, and "two consecutive equal nonzero slots" is UNSAT for every j (`code/single_check.py`,
`logs/p144_single.jsonl`).

## 3. Theorems 18.3–18.6 (runs of 2–5 in G; computer-assisted)

By the levelled-cover + max-plus chain method of addendum 17 (scripts byte-identical to the reviewed ones;
`NOR=1` drops every (R) and changes nothing else — two lines of `tp.py`):

- **Theorem 18.3 (pair).** U = (0,1): every χ satisfying G(U) has S ≤ 2b − 2 = V − 5, every odd V ≥ 9.
- **Theorem 18.4 (3-run).** U = (0,1,2): S ≤ 2b − 1 = V − 4, every odd V ≥ 9.
- **Theorem 18.5 (4-run).** U = (0,1,2,3): S ≤ 3b − 4, every odd V ≥ 11.
- **Theorem 18.6 (5-run).** U = (0,1,2,3,4): S ≤ 3b − 3, every odd V ≥ 11.

All four are sharp (exact G maxima by `code/mx.py`: V = 9/11…17, `logs/p140.jsonl`). Verification (`code/verifyB.py`,
outputs `verify/verify_G2.json` … `verify_G5.json`): kept cover cases 1 / 5 / 27 / 100; FIX ranges −1..1 / −2..2 / −3..3
(the 5-run scanned over −12..12 at V = 21, 25 with a second solver); every chain re-checked at V = 25 labels with
Glucose 4; the union of cubes covers each level; each kept case is needed; negative controls fire; 4 / 20 / 108 / 400
direct checks on full G instances at V = 11…17 with 0 violations. The cold review additionally rebuilt every chain table
at V = 19, 21 with an independent encoder (`referee/`). (At V = 9 the 4- and 5-run statements are not asserted; their
fixed blocks need V ≥ 11.)

## 4. Theorem 18.7 (Run Theorem) and corollaries

Piece values g(1) = b, g(2) = 2b − 2, g(3) = 2b − 1, g(4) = 3b − 4, g(5) = 3b − 3 (Lemma 18.2, Theorems 18.3–18.6).
Savings s(p) = p·b − g(p): s(1) = 0, s(2) = 2, s(3) = b + 1, s(4) = b + 4, s(5) = 2b + 3.

**Theorem 18.7 (runs).** Let V be odd ≥ 11 and let U ⊂ Z_V be partitioned into pieces, each a run of length 1–5, ordered
piece by piece with each run in increasing order. Then every χ satisfying T(U) has
  S_U(χ) ≤ h·b − Σ_pieces s(piece),  h = |U|.
*Proof.* Lemma 18.1, then shift invariance (Lemma 17.4 for G) to move each run to the origin, then Lemma 18.2 and
Theorems 18.3–18.6. ∎

**Corollary 18.8 (depth law for long runs).** A single run of k ≥ 3 consecutive vertices, in increasing order, satisfies
S ≤ f_b(k) − Δ with Δ = max over partitions of k into parts of sizes 1–5 of Σ s(parts) − k(k−1)/2. In particular, for odd
V ≥ 11, S ≤ f_b(k) for every k = 3, …, k*(b), where (table `logs/p145b_margins.txt`, script `code/margins2.py`)
k*(b) = 5, 5, 6, 8, 10, 10, 16, 33, 81, 801 for b = 4, 5, 6, 8, 10, 12, 20, 40, 100, 1000; asymptotically k* ≈ 0.8b
(the all-5 partition gives k(2b+3)/5 ≥ k(k−1)/2 ⇔ k ≤ (4b + 11)/5). Without the 5-run (parts of sizes 1–4) the range
is ≈ 2b/3.

**Corollary 18.9 (general sets).** Let U, |U| = h, contain disjoint runs — p₂ of length 2, p₃ of length 3, p₄ of length 4,
p₅ of length 5 — placed anywhere (any gaps, any interleaving with the rest of U), and order U piece by piece (those runs
in increasing order, the remaining points as singleton pieces). Then
  S_U ≤ hb − 2p₂ − (b+1)p₃ − (b+4)p₄ − (2b+3)p₅,
so the depth law S_U ≤ f_b(h) holds in this ordering whenever 2p₂ + (b+1)p₃ + (b+4)p₄ + (2b+3)p₅ ≥ h(h−1)/2.
Examples: two 3-runs at any gap, every odd V ≥ 17; any union of 5-runs of total size h ≤ (4b + 11)/5; a 3-run and a
2-run at any gap, every odd V ≥ 17.

For uniform chirotopes satisfying (R) these bounds hold for the stated ordering sums; with Lemma A1-OM they bound
|S_χ(U)| as in addenda 13–17 (that bridge is reviewed there, not here). For a single run the depth law was already known
in the stronger every-map form when E ≤ 3 (Theorem B line of work); what is new here is several runs at ANY spacing —
which sign-pattern arguments provably cannot do — at the price of the range h ≲ 0.8b.

## 5. How to re-run everything

Python 3.12+ with python-sat; run from `code/` (env `NOR=1` = family G). Verification of 18.3–18.6 (~1 s, 1 s, 5 s, 1 min):

    NOR=1 U3=0,1       SLOPE=1/1/-1 python3 -I verifyB.py out.json ../covers/g2_L0.json
    NOR=1 U3=0,1,2     SLOPE=1/1/1  python3 -I verifyB.py out.json ../covers/g3_L-1.json ../covers/g3_L0.json ../covers/g3_L1.json
    NOR=1 U3=0,1,2,3   SLOPE=3/2/1  python3 -I verifyB.py out.json ../covers/g4_L-2.json ../covers/g4_L-1.json ../covers/g4_L0.json ../covers/g4_L1.json ../covers/g4_L2.json
    NOR=1 U3=0,1,2,3,4 SLOPE=3/2/3  python3 -I verifyB.py out.json ../covers/g5_L-3.json ../covers/g5_L-2.json ../covers/g5_L-1.json ../covers/g5c_L0.json ../covers/g5b_L1.json ../covers/g5_L2.json ../covers/g5_L3.json

Compare with `verify/verify_G*.json`. Exact maxima: `python3 mx.py V U fam` (fam T or G). Lemma 18.2:
`python3 single_check.py`. Gluing sanity: `python3 glue_test.py V "0,1,2|3,4,5"` (`logs/p143a.jsonl`). Corollary
arithmetic: `python3 margins2.py` (`logs/p145b_margins.txt`). Covers were found by `cover3b.py` (logs in `logs/`).
Pre-registrations: `logs/prereg7.txt` (P140–P147, written before each run).

## 6. Review

Cold-reviewed 2026-12-04 in a fresh session from the bundle alone (`referee/REPORT-UG-coldreview-2026-12-04.md`, code in
`referee/`): Lemma 18.1 CONFIRMED (proof steps checked on the code's clause sets; 49 multi-piece shapes at V = 9–15 with
an independent encoder, the bound tight piece by piece); Lemma 18.2 CONFIRMED; Theorems 18.3–18.6 CONFIRMED (sharp;
independent chain tables at V = 19, 21; full FIX ranges); Theorem 18.7 CONFIRMED (shift invariance for G verified as
clause-set equality); Corollaries CONFIRMED WITH FIXES (the V ≥ 11 range and the regenerated margins table above are the
fixed versions; the ordering in 18.9 is now stated). Nothing refuted.
