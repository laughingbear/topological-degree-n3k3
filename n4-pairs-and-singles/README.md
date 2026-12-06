# n = 4: far adjacent pairs mixed with far single points (2026-12-05)

Nineteenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3), cyclic polytopes C(V,4), odd V. Notation as in
the earlier addenda: b = (V−3)/2, f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); Lemma M and slots
([n4-adjacent-pairs/](../n4-adjacent-pairs/README.md)); Theorem 12.1, its Step 1 (averaging), Step 2 (partner trick +
end triples) and Lemma 12.2 (the pair–pair cross lemma) ([n4-far-pairs/](../n4-far-pairs/README.md)); (R), GP, uniform
chirotopes, Lemma A1-OM (eleventh addendum). Found with Claude. Everything below was checked in a cold review in a
fresh session before publication (`referee/`, verdict CONFIRMED WITH FIXES — wording only, no mathematical error; the
fixed text is used), and all four DRUP certificates were verified with drat-trim (`certs/drat-trim-results-2026-12-05.txt`).
Not peer-reviewed.

**In one paragraph.** Theorem 12.1 bounds k far adjacent pairs; Theorem P bounds far single points. Mixing them was open
because the single–single and pair–single savings are invisible to window lemmas: they come from Theorem P's vertex-based
(two-twist) accounting, which does not split over slots. The fix is a *fold-rule potential* on each single's fan: a 0/½
credit φ(v) read off one bracket, against which every free step pays at most ½ (Lemma 19.2, three lines). With the
potential in place, the single–single and pair–single interactions become finite *pattern-level* statements on at most 11
points — gadget SS (≤ 3, fully by hand, Lemma 19.3) and gadget SA (≤ 9/2, hand proof of 1.5 of its 2 units, the last ½ by
a drat-trim-verified DRUP certificate, Lemma 19.4) — needing no relations at all. Only the pair–pair interaction needs
(R) + GP, through the published Lemma 12.2. Summing (Theorem 19.1): k far pairs plus m far singles cost at least k units
below the depth law, |S| ≤ f_b(2k+m) − k. New is k ≥ 2 pairs with m ≥ 1 singles.

## 1. Statement

Let V be odd and U = P₁ ∪ … ∪ P_k ∪ {z₁, …, z_m}: P_i = {y_i, x_i = y_i+1} adjacent pairs, z_j single points, the pieces
in cyclic order with every gap (number of points not in U between consecutive pieces) at least 4; h = 2k + m.
Windows: Win(P) = {y−2, …, x+2} (six points), Win(z) = {z−2, …, z+2} (five points) — pairwise disjoint by the gaps.

**Theorem 19.1 (computer-assisted; conditional on Lemma A1-OM).** For every uniform rank-4 chirotope χ satisfying (R),
  |S_χ(U)| ≤ f_b(2k + m) − k.
For every real vertex map whose brackets are all nonzero and satisfy (R), the same bound holds without Lemma A1-OM.

**Corollary 19.5.** If a half-space set U of a real vertex map C (all 4×4 minors nonzero) has this shape, then
|deg C| ≤ f_b(h) − k. (Apply the theorem to C^(U): it lies in a closed half-space, so a totally cyclic 5-set — which
would give Σ λ_i C_i = 0 with all λ_i > 0 — is impossible, i.e. (R) holds; and |S_{C^(U)}(U)| = |deg C| by (A2).)

Known special cases: k = 0 is in Theorem P's range; m = 0 is Theorem 12.1; k = 1 is Theorem Q⁺ (eleventh addendum,
reviewed) with t = 0, in greater generality. **New: k ≥ 2 pairs with m ≥ 1 singles.** The proof actually bounds the
pair-together ordering average of any sign function satisfying (R) and GP on Win(P) ∪ Win(Q) for all pairs P ≠ Q (for
k ≤ 1, of every sign function, with no relation anywhere); the chirotope hypothesis only makes that average equal S_χ(U).

## 2. Proof

**Step 1 (averaging, as 12.1).** S equals the average of the Lemma M ordering sums (fan side +1) over the orderings that
keep each pair together. In this average, for any two pieces the relative order, and each pair's internal order, are
independent fair coins.

**Step 2 (where each slot goes).** Every slot of every fan, in every ordering, is assigned to exactly one term:

| fan of | slot in | term |
|---|---|---|
| pair P | Win(Q), Q another pair | Lemma 12.2 for {P, Q} |
| pair P | Win(z), z a single | gadget SA(z, P) |
| pair P | no other window | own(P) (12.1 Step 2) |
| single z | Win(P), P a pair | gadget SA(z, P) |
| single z | Win(z′), z′ another single | gadget SS(z, z′) |
| single z | no other window | free steps of z (Lemma 19.2) |

A slot's value depends only on the brackets of {u−1, u, u+1, j, j+1}, so a slot in Win(Q) depends on the ordering only
through whether Q precedes u and (for u in a pair) whether u's partner precedes u.

**Lemma 19.2 (free step; by hand).** For a single z, any twist N not containing z, and any slot (v, v+1) of z's fan:
  slot + φ(v+1) − φ(v) ≤ 1/2,  where φ(v) = 1/2 if r_v = [z−1, z, z+1, v] > 0 in χ^N, else 0.
*Proof.* Value +1 needs r_v > 0 > r_{v+1}: 1 + 0 − 1/2 = 1/2. Value −1 needs r_v < 0 < r_{v+1}: −1 + 1/2 − 0 ≤ 1/2.
Value 0: |Δφ| ≤ 1/2. ∎ Equality exactly on (r_v, r_{v+1}) = (+, −) with slot +1 and (−, +) with slot 0; a step with
r_v = r_{v+1} loses ≥ 1/2. (Checked exhaustively on every slot at V = 13, 17, 21; the reversed potential fails:
`logs/hybcheck.log`.) Since r_v contains no point of U other than z when v ∉ U, φ at a window boundary does not depend
on the ordering. Telescoping the free steps along z's whole fan (v = z+2 to z−2):
  (free slots) ≤ (#free)/2 + φ(z+2) − φ(z−2) + Σ_regions [φ(exit) − φ(entry)], so
  w_z ≤ (#free)/2 + 1/2 + Σ_regions [region slots + φ(exit) − φ(entry)],
a region being the run of z's slots inside one other piece's window.

**Lemma 19.3 (gadget SS; by hand).** For two far singles z, z′, averaged over their two relative orders:
[z's 4 slots in Win(z′) + φ_z(exit) − φ_z(entry)] + [the same for z′ in Win(z)] ≤ 3 (baseline 4).
*Proof.* By Lemma 19.2 each region is ≤ 2, minus 1/2 per non-tight step. In z's region only r_{z′} depends on the order
(it contains z′). Flipping r_{z′} toggles the alternation of the steps (z′−1, z′) and (z′, z′+1) together, so over the
two orders these two steps contain at least two non-alternating incidences: loss ≥ 1 over the two orders. The same for
z′'s region. ∎ (Exact maximum 3 by SAT at pattern level — no relations; DRUP certificate `certs/cert_SS_ge25.*`,
drat-trim VERIFIED.)

**Lemma 19.4 (gadget SA; hand proof of 1.5 of its 2 units, the last 1/2 by certificate).** For a far single z and pair P,
averaged over the two relative orders and P's two internal orders:
[z's 5 slots in Win(P) + φ(exit) − φ(entry)] + [the 4 + 4 slots of y's and x's fans in Win(z)] ≤ 9/2 (baseline 13/2).
- *z-part ≤ 2 (hand):* only r_y, r_x depend on the order and flip together, toggling the alternation of the steps
  (y−1, y) and (x, x+1): loss ≥ 1 over the two orders.
- *P-part ≤ 3 (hand):* in each fan of P, twisting the partner flips every r^{(u)}, so the boundary potential terms cancel
  over the two partner states; twisting z flips only r^{(u)}_z, which as in SS costs ≥ 1 over the two z-states.
- *Joint ≤ 9/2 (computer):* the two parts share six 4-sets ({z−1,z,y−1,y}, {z,z+1,y−1,y}, {z−1,z,y,x}, {z,z+1,y,x},
  {z−1,z,x,x+1}, {z,z+1,x,x+1}); exact maximum by SAT at pattern level (all relation settings give the same value),
  DRUP certificate `certs/cert_SA_ge37.*`, drat-trim VERIFIED. OBJ scaling in the code: OBJ = 8 × per-ordering average;
  the claim is OBJ ≤ 36, attained.
- *Placement independence:* the gadget values are functions of the brackets of the ≤ 11 window points alone. For a
  cyclic-order-preserving bijection σ of Z_V, χ^σ(T) := χ(σ⁻¹T) on ordered tuples is alternating with
  slot_{χ^σ}(σu, σj, σN) = slot_χ(u, j, N) termwise, likewise φ, and χ ↦ χ^σ is a bijection of all alternating sign
  functions — so the pattern-level maxima are the same at every placement and every V. (Also sampled at 54 placements,
  V = 13…25, windows straddling label 0, P on either side of z: `logs/hybcheck.log`.)

**Pairs (published).** own(P) ≤ (#own slots of both fans)/2 − 1 (each own slot is nonzero in at most one partner state;
the two end triples are own slots since gaps ≥ 4, each ≤ 2 instead of 3). Lemma 12.2: the cross slots of P toward Q and
of Q toward P average ≤ 6 per ordering (baseline 10); its hypotheses hold here — the 12 window points contain no point
of a third piece, and the two coins are independent and uniform. (Encoder calibration: `logs/xmix_V21.log` reproduces
CROSS = 48 with (R)+GP and 56 without.)

**Step 3 (adding up).** Own slots per pair: 2(V−4) − 10(k−1) − 8m; free slots per single: V − 4 − 5k − 4(m−1).
Per ordering-average,
  S ≤ Σ_P [(V−4) − 5(k−1) − 4m − 1] + 6·C(k,2) + Σ_z [(V−4−5k−4(m−1))/2 + 1/2] + (9/2)km + 3·C(m,2)
    = hb − 2k² − 2km − m²/2 + m/2 = f_b(h) − k   (V = 2b+3; both sides expand to the same polynomial).
The lower bound: apply the upper bound to −χ — the class of uniform chirotopes with (R) is closed under negation and
S_{−χ}(U) = −S_χ(U), every slot changing sign (the potentials themselves are not invariant, φ_{−χ} = 1/2 − φ_χ, but this
is not used). ∎

## 3. Verification (code and logs in this folder)

1. `logs/xmix_V21.log` (`code/xmix.py`): calibration against Lemma 12.2, and the failure of a window-only accounting for
   singles — relations inside windows do nothing for single–single and single–pair cross slots (motivation).
2. `logs/lemX.log`, `logs/lemXr.log`: the vertex-based two-twist sums are pattern-tight but carry no pair–single saving
   on their own (motivation for the potential).
3. `logs/hyb_V21.log` (`code/hyb.py`): SA = 36, SS = 24 (OBJ units) under none/(R)/GP/both — the gadgets are pattern-level.
   `logs/hybcheck.log` (`code/hybcheck.py`): Lemma 19.2 on every slot; 54 placements; the φ = 0 controls fail (40, 32).
4. `logs/sasplit.log` (`code/sasplit.py`): SA's z-part = 2.0 and P-part = 3.0 exactly; joint 4.5.
5. `logs/cert.log`, `logs/rupdbg.log`, `certs/` (`code/cert.py`, `code/rupdbg.py`): Glucose 4 DRUP proofs of
   "OBJ ≥ 37 UNSAT" (SA, 1,035 lemmas) and "OBJ ≥ 25 UNSAT" (SS, 142 lemmas), with SAT witnesses at 36/24; every lemma
   RUP-checked by MiniSat propagation. The small plain-RUP checker in `cert.py` wrongly rejects the proofs — the CNFs
   contain clauses with repeated literals (weighted literals fed to the totalizer), which that checker never propagates
   as unit; deduplicated, it accepts both (diagnosis from the cold review). **drat-trim verifies all four certificates —
   ours and the referee's independent ones — `s VERIFIED` each (`certs/drat-trim-results-2026-12-05.txt`).**
6. `logs/e2e.log`, `logs/e2e_V17k2.log` (`code/e2e.py`): end-to-end maxima over ALL sign functions of the pair-together
   ordering average. k = 1 (V = 15, 17, three shapes): never above f − k, attained. k = 2 with (R)+GP on the pair-window
   unions: V = 21 and V = 17 (every gap exactly 4, windows touching): never above f − k, attained; without relations both
   exceed f − k (the pair–pair unit needs GP, as Lemma 12.2 says). So the bound is sharp at relaxation level for k ≤ 2.

## 4. What is NOT claimed

Gaps < 4 (see the project's covering records for why gap-1 contacts need new machinery); blocks of length ≥ 3; sharpness
for k ≥ 2 beyond the relaxation; anything for even V.

## 5. Review

Cold-reviewed 2026-12-05 in a fresh session from the review bundle alone (`referee/REPORT-Lstar-coldreview-2026-12-05.md`,
all referee code and logs in `referee/`): all eight checklist items CONFIRMED (four "with fixes" — wording and typos
only, no mathematical error). The referee rebuilt the Lemma M evaluator, the gadget values (brute force, MILP, CP-SAT),
both certificates (own CNFs and DRUP proofs, also in `certs/`), the Step 2 partition (150 shapes mechanically), the
Step 3 algebra (symbolically), and the end-to-end maxima for k ≤ 1 with an independent encoder — everything matched.
The fixes (novelty wording k ≥ 2, one sign typo in a displayed intermediate line, the shared-bracket count, the χ ↦ −χ
wording, the RUP-checker diagnosis, the placement-invariance argument) are incorporated above.
