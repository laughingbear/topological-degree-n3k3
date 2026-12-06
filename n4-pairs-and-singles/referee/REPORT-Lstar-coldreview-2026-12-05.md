# Cold referee report: Theorem L* (far adjacent pairs mixed with far single points), 2026-12-05

Referee: Claude (Fable 5.1), fresh session, working from the bundle `lstar-review-2026-12-05.zip` only. Published inputs (Lemma M,
(A1)/(A2), Theorem 12.1 with Steps 1–2, Lemma 12.2, Lemma A1-OM, Theorem P) were assumed as the prompt allows; I re-read the
published statements of Lemma M and of Theorem 12.1 / Lemma 12.2 (addendum 12 text) to check that they are used with their hypotheses.
All referee code is in `referee-Lstar-2026-12-05.zip` (`ref/`), independent of the bundle's code except for one explicit
cross-check script (`check_encoder.py`) that imports the bundle's encoder to compare it with mine. Commands and outputs: §6.

## 0. Verdicts

| Item | Verdict | One line |
|---|---|---|
| 1. Step 2: slot partition and dependence | **CONFIRMED** | Checked mechanically on 150 shapes (k ≤ 2, m ≤ 3, V = 11–23, windows across the edge (V−1, 0)): every slot in exactly one class, counts as in Step 3, reduced-state dependence exact, boundary φ ordering-independent, bookkeeping identity exact. |
| 2. Lemma F, equality cases, telescoping, φ at boundaries | **CONFIRMED WITH FIXES** | Lemma F and its equality cases are right (hand + exhaustive). The first displayed telescoping line has a **sign typo** (the region term must be `+ Σ[φ(exit) − φ(entry)]`); the second line and the code are right. |
| 3. Gadget SS: hand proof, value 3 | **CONFIRMED** | Hand proof correct. Max 3 recomputed by brute force over its 22 brackets, by a HiGHS MILP and by CP-SAT; attained. |
| 4. Gadget SA: hand parts, value 9/2, certificates, placements | **CONFIRMED WITH FIXES** | z-part ≤ 2 and P-part ≤ 3 by hand are right; 9/2 recomputed by an exact brute force (split on the shared brackets), MILP and CP-SAT; 824 SA / 417 SS placements V = 11–27 all give 36 / 12 (×8 / ×4 units); invariance argument written out (§2.4). Both DRUP certificates verified by my own checker with drat-trim's deletion rule (drat-trim itself could not be installed here, see §2.4c). **Fixes:** the two parts share six brackets, not two; the bundle's own checker fails because the CNFs contain clauses with repeated literals, not because of the proofs. |
| 5. Lemma 12.2 and 12.1 Step 2 used with their hypotheses | **CONFIRMED** | Six-point windows disjoint, 12 window points contain no third piece, four states uniform and independent; own slots and end triples see only the partner. |
| 6. Step 3 algebra and the lower bound | **CONFIRMED WITH FIXES** | Identity verified symbolically (sympy) and all slots accounted. The parenthetical "gadget statements are invariant under χ ↦ −χ" is not literally true (the potential φ is not), but is not needed: the class is closed under negation and S_{−χ} = −S_χ. |
| 7. Corollary for real maps | **CONFIRMED** | C^(U) has nonzero brackets, lies in a closed half-space, so no 5-set is totally cyclic ((R) holds); (A1) makes every ordering sum equal, so A1-OM is not needed; |S_{C^(U)}(U)| = |deg C| by (A2). |
| 8. Novelty | **CONFIRMED WITH FIXES** | k = 0: Theorem P; m = 0: Theorem 12.1; **k = 1 is already Theorem Q⁺ (addendum 11, cold-reviewed 12-03), in greater generality**, so "New: k ≥ 1 with m ≥ 1" in CLAIMS §1 overstates; `LSTAR-section.md` ("new: k ≥ 2") is right. Nothing in the external literature. |

**Overall: Theorem L* is CONFIRMED WITH FIXES** (typos and wording only; no mathematical error found). Everything stated more strongly
than shown is listed in §3, everything stated more weakly than shown in §4. The end-to-end relaxation maxima were reproduced with my own
encoder for k ≤ 1 (incl. the smallest instance V = 11) and for the two-pair calibration; my k = 2, m = 1 run at V = 17 is reported in §2.9.

## 1. Foundations I checked first

- **F1. Lemma M evaluator.** `lemmam.py` implements the published Lemma M (fan side +1) in its p/q/τ form, its own degree routine
  (cone membership of a generic u over the facets of C(V,4)), and (A1). On 510 random (map, y, N) cases at V = 7–13 and 125 trig-map cases
  at V = 13–17 (|w| up to 6): w_y(C^(N)) = deg C^(N) − deg C^(N ∪ y) in every case; all ordering sums of random 3-sets agree (`logs/lemmam.log`,
  `logs/check_encoder.log`). The CLAIMS' slot formula (g, h, r_j, r_{j+1}) is the same statement: h = −q_j and r_k = −τ_k.
- **F2. The bundle's encoder.** `xmix.Enc.slot` evaluated on random sign functions (V = 11, 13, 17, 480 slots with twists) agrees with
  F1 in every case, and its p/m literals are forced, not merely consistent. Its (R) clause forbids exactly the two all-equal patterns.

## 2. Item by item

### 2.1 Step 2 (item 1): CONFIRMED
`step2_partition.py` builds 150 shapes (every (k, m) with k ≤ 2, m ≤ 3, 6k + 5m ≤ V, V = 11, …, 23, gaps exactly 4 except the last, each
rotated so that a window straddles label 0) and, for every ordering that keeps pairs together, every fan and every slot:
- the table's five classes are exhaustive and disjoint (6,477 slots, 0 exceptions) — this is immediate since the windows are pairwise
  disjoint and an edge cannot have both ends in two of them;
- the counts are Step 3's: own slots 2(V−4) − 10(k−1) − 8m per pair, 5(k−1) and 4m cross slots per pair fan, free slots V−4−5k−4(m−1),
  5k and 4(m−1) cross slots per single;
- the six end-triple slots of every pair are own slots;
- dependence: on random χ, the slot value in χ^N equals the value in χ^{N ∩ ({partner} ∪ Q)} (Q the window's piece) for every ordering;
  this is the published fact that the five points {u−1, u, u+1, j, j+1} lie in Win(piece of u) ∪ Win(Q), and with gaps ≥ 4 no third piece has a
  point in a window (the nearest other point is 5 away from Q);
- the boundary potentials: [z−1, z, z+1, v] for v = q−2, q+2 is the same in χ^N for every ordering (its four points avoid U∖z);
- the exact identity "average of the ordering sums = Σ over slots of the average of the reduced-state values" holds on random χ.

### 2.2 Lemma F, telescoping, φ at boundaries (item 2): CONFIRMED WITH FIXES
Lemma F is a statement about the four brackets of one slot: +1 needs r_v > 0 > r_{v+1}, −1 needs r_v < 0 < r_{v+1} (from Lemma M, since
r_k = −τ_k), and then slot + φ(v+1) − φ(v) is 1/2, −1/2, or (slot 0) |Δφ| ≤ 1/2. Equality exactly on (+, −) with slot +1 and (−, +) with slot 0;
(+, +) and (−, −) give value 0, loss 1/2. Exhaustively: max of 2·(slot + φ(v+1) − φ(v)) over all patterns is 1 at every slot (V = 13, both
twists), and 3 for the reversed potential (`logs/gadgets.log`). Summing over the whole fan gives w_z ≤ (V−4)/2 + 1/2 = b, Lemma T's bound, a
consistency check on the direction.

**Fix (sign typo).** Summing slot_v ≤ 1/2 + φ(v) − φ(v+1) over the free steps and telescoping along the path z+2, …, z−2 gives
  (free slots) ≤ (#free)/2 + φ(z+2) − φ(z−2) **+** Σ_regions [φ(exit) − φ(entry)],
because Σ_free [φ(v) − φ(v+1)] = [φ(z+2) − φ(z−2)] − Σ_regions [φ(entry) − φ(exit)]. The CLAIMS' first displayed line has "−"; its second line
(w_z ≤ (#free)/2 + 1/2 + Σ_regions [region slots + φ(exit) − φ(entry)]) is right, and `hyb.single_row` encodes +φ(exit) − φ(entry). So the
gadgets bound the right quantity; only the intermediate line needs the sign corrected.

Remarks. With a gap of exactly 4 two windows are adjacent (q+2, q+3); the edge between them is a free step (one end in each window), so
consecutive regions are always separated by a free step; the telescoping would be fine even if they touched. The first and last edges of a
single's fan are always free (z+2, z−2 lie in no other window).

### 2.3 Gadget SS (item 3): CONFIRMED
Hand proof: tightness of a step needs r_v ≠ r_{v+1}; the order affects only r_{z′} in z's region (and the g, h of two slots, which the proof does
not need); flipping r_{z′} turns the pair of indicators ([r_{z′−1} = r_{z′}], [r_{z′} = r_{z′+1}]) into its complement, so the two orders together
contain exactly two non-alternating incidences on those two steps; each costs ≥ 1/2; the same for z′; so the two-order total is ≤ 8 − 2 = 6,
average ≤ 3. Correct. Value: my `gadgets.py` builds the gadget from F1's literals and maximises 2·(sum over the two orders) by three independent
backends: brute force over all 2^22 assignments of the 22 brackets involved, HiGHS MILP, CP-SAT: all give 12, i.e. **3 per ordering**, attained
(witness re-evaluated by the plain evaluator in `own_cert.py`).

### 2.4 Gadget SA (item 4): CONFIRMED WITH FIXES
(a) *Hand parts.* z-part: twisting P flips r_y and r_x only (and g, h of the edges containing y or x, unused); the two steps (y−1, y) and (x, x+1)
have their alternation toggled, the step (y, x) does not; so the two orders lose ≥ 1 together: average ≤ 5/2 − 1/2 = 2. Correct, and exact (16/8).
P-part: Lemma F applies to any fan (it is a four-bracket statement); r^{(u)}_v contains u's partner for both fans, so the two boundary terms cancel
over the two partner states; the z-flip toggles the alternation at (z−1, z), (z, z+1): per fan and partner state loss ≥ 1 over the two z-states;
average ≤ 3. Correct, and exact (24/8). A simpler proof of the P-part bound is in §5.

(b) *Joint value 9/2.* `gadgets.py`: exact brute force (the z-part reads 16 brackets, the P-part 22, they share 6; maximise each part over its
own brackets for each of the 2^6 assignments of the shared ones and add), HiGHS MILP, CP-SAT: all give **36 = 8 × 4.5**, attained. `own_cert.py`
produces my own CNF (own literals, pysat totalizer) with Glucose 4 DRUP proofs of "≥ 37 UNSAT" / "≥ 13 UNSAT" and SAT witnesses at 36 / 12, the
witnesses re-evaluated with the plain evaluator.

**Fix.** CLAIMS: "the two parts share the brackets [z−1, z, y, x] and [z, z+1, y, x]". They share **six** 4-sets: {z−1, z, y−1, y}, {z, z+1, y−1, y},
{z−1, z, y, x}, {z, z+1, y, x}, {z−1, z, x, x+1}, {z, z+1, x, x+1} — the g/h brackets of z's slots at the three edges (y−1, y), (y, x), (x, x+1) are
(up to sign) the g/h brackets of P's fans at the two edges (z−1, z), (z, z+1). Nothing depends on this count.

(c) *Certificates.* drat-trim could not be obtained in this session (git clone and pip were refused by the session's permission layer, as in
the author's session). `drupcheck.py` is my own forward DRUP checker (two watched literals, deletions honoured, independent of pysat). Results
(`logs/drupcheck_bundle_certs.log`):
- deletions ignored (a forward RUP check; sound on its own): SA 1,035 lemmas, SS 142 lemmas, all RUP, empty clause derived — **both VERIFIED**;
- deletions honoured with drat-trim's rule "ignore the deletion of a clause that is unit under the root-level assignment" (MiniSat-family solvers
  delete the reason clauses of root units without logging the unit; drat-trim ignores 337 / 2 such deletions here): **both VERIFIED**;
- deletions honoured literally: SA fails at lemma 351, which needs the original binary clause [6939, −6959] deleted at proof line 3011 (a reason
  clause of a root-level unit). This is the known logging quirk, not a defect of the proof; drat-trim would report it as ignored unit deletions.
Why the author's `cert.py` checker rejects the proofs (left "not investigated" in the CLAIMS): the CNFs contain clauses with repeated literals
(50 in SA, 48 in SS, e.g. [−6067, −6067, 6713]), produced by passing weighted (repeated) literals to the totalizer; that checker counts a repeated
literal as two unassigned literals and never propagates such a clause as unit. With the clauses deduplicated, the author's own checker accepts
both proofs (`logs/drupcheck_bundle_certs.log`, last lines; `own_cert.py` dedupes on input). So "a bug in that checker, not in the proofs" is right.
A run of drat-trim on your own machine is still advisable for the record; it takes seconds:
`drat-trim cert_SA_ge37.cnf cert_SA_ge37.drup` and `drat-trim cert_SS_ge25.cnf cert_SS_ge25.drup` (and the same for my `own_cert_*`).

(d) *Placement independence.* Checked: 824 SA placements and 417 SS placements at V = 11, 13, …, 27 (every placement whose window straddles the
edge (V−1, 0), plus a spread of others; P on both sides of z), all 36 / 12; also the instances where every point is a window point (SA at V = 11,
z = 0, P = (5, 6); SS at V = 10) give 36 / 12 (`logs/placements.log`). The argument: the gadget value is a function of the brackets of the 11
(resp. 10) window points only, each written in the Lemma M order (u−1, u, j, j+1), (u+1, u, j, j+1), (u−1, u, u+1, j), (u−1, u, u+1, j+1) with the
twist factor (−1)^{|T ∩ N|}, and the potential [r_v > 0]. If σ is any bijection of Z_V preserving the cyclic order and χ^σ(T) := χ(σ^{−1}T) on
ordered tuples, then χ^σ is alternating and slot_{χ^σ}(σu, σj, σN) = slot_χ(u, j, N) termwise (the same brackets with the same labels, |σT ∩ σN| =
|T ∩ N|), likewise φ. So the gadget value at the shifted placement for χ^σ equals the value at the original placement for χ, and χ ↦ χ^σ is a
bijection of the set of all alternating sign functions (in the sorted-label storage it multiplies the stored sign of a 4-set that wraps past V−1
by the sign of the re-sorting permutation, still a bijection). Hence the pattern-level maximum is the same at every placement and every V, and
"P on either side of z" is the same cyclic configuration. For the (R)/GP-restricted versions the published 12.2 argument applies (a cyclic
rotation of a sorted 5-set leaves every term (−1)^i χ(Q∖Q_i) unchanged: moving the smallest label to the end is an odd permutation of the four
remaining labels and shifts i by one). The gadgets need no relation anyway: the value is 36 / 12 with none, (R), GP, or both (bundle log
`hyb_V21.log`; my computation is at pattern level, the weakest family).

### 2.5 Lemma 12.2 and Theorem 12.1 Step 2 (item 5): CONFIRMED
Lemma 12.2 (addendum 12 text): A, B two disjoint runs of six consecutive points, sign function with (R) on every 5-subset and GP on every
6-subset of A ∪ B, CROSS = sum over the four fans and the four states (∅, partner, other pair, both) of the five cross slots: CROSS ≤ 24. In L*:
Win(P), Win(Q) are disjoint six-runs (gaps ≥ 4; adjacent runs when a gap is exactly 4, which the lemma allows and was checked in addendum 12);
a uniform chirotope with (R) satisfies (R) and GP on every subset; the five points of a cross slot lie in Win(P) ∪ Win(Q), which contains no point of
a single (mechanically checked in 2.1); the state (partner before u, Q before P) is uniform on four values and the two coins are independent
(product of a uniform block permutation and independent internal orders), so the cross slots contribute CROSS/4 ≤ 6 to the average. All five
cross edges towards Q are slots of both fans of P (the fan of u runs over j = u+2, …, u−3, and Win(Q) starts at least 3 past x and ends at
least 3 before y when the gaps are ≥ 4; the same for the four edges of a single's window). Step 2 of 12.1 with singles present: an own slot's
edge lies in no other window, so it contains no point of another piece (a point q of a piece has q±1 ∈ Win(q)), and u±1 ∉ U; so it depends on the
partner only, and the partner trick (nonzero in at most one partner state) applies verbatim. The six end-triple slots are own slots (checked
mechanically; with a gap of exactly 4 the edge (y+3, y+4) has y+4 = z−2 in Win(z) but y+3 outside it). The identities (E1), (E2) behind "≤ 2 per
triple" are bracket identities valid for every sign function.

### 2.6 Step 3 and the lower bound (item 6): CONFIRMED WITH FIXES
`step3_algebra.py` (sympy): with V = 2b + 3,
  k[(V−4) − 5(k−1) − 4m − 1] + 6·C(k,2) + m[(V−4−5k−4(m−1))/2 + 1/2] + (9/2)km + 3·C(m,2) = (2k+m)b − 2k² − 2km − m²/2 + m/2 = f_b(2k+m) − k,
and the slot counts add up to h(V−4). Lower bound: −χ is again a uniform chirotope with (R) (all five signs of a 5-set flip; GP products are
unchanged), and S_{−χ}(U) = −S_χ(U) since every slot changes sign in every ordering; applying the upper bound to −χ gives the lower bound. **Fix
(wording):** the gadget *statements with potentials* are not invariant under χ ↦ −χ (φ_{−χ} = 1/2 − φ_χ); this is not needed, only the closure of
the class and S_{−χ} = −S_χ are.

### 2.7 Corollary (item 7): CONFIRMED
If U is a half-space set of C (ℓ > 0 on C_U, ℓ ≤ 0 off U, nonzero minors), C^(U) has ℓ ≤ 0 everywhere. A totally cyclic 5-set would give Σ λ_i C_i = 0
with all λ_i > 0 (λ_i = ±(−1)^i det(Q∖Q_i) by Cramer), hence Σ λ_i ℓ(C_i) = 0 with all terms ≤ 0, so all five vectors lie in the hyperplane ℓ = 0,
contradicting the nonzero minors; so (R) holds for C^(U). For a real
map all ordering sums equal S by (A1), so Lemma A1-OM is not used. S_{C^(U)}(U) = deg C^(U) − deg C = −S_C(U) = −deg C by (A2). ∎

### 2.8 Novelty (item 8): CONFIRMED WITH FIXES
- k = 0: Theorem P (sparse sets; gaps ≥ 4 are a special case). m = 0: Theorem 12.1 (the proof reduces to it: no single, no SA/SS/F terms).
- **k = 1: Theorem Q⁺** (`topdeg-theorem-Qplus-2026-12-02.md`; INDEX: cold-reviewed 12-03, CONFIRMED, in the addendum-11 bundle): one adjacent
  pair {y, x} plus pairwise non-adjacent Z ⊆ {y+4, …, y−3}, t = [y+4 ∈ Z] + [y−3 ∈ Z]; odd V, t ≤ 1 ⟹ |S| ≤ f_b(h) − 1, for every sign pattern
  via four ordering sums. L* with k = 1 has Z ⊆ {y+6, …, y−5}, so t = 0: it is a special case of Q⁺ (which allows gap 3 on the left of the pair and
  singles at distance 2 from each other). CLAIMS §1 "New: k ≥ 1 with m ≥ 1 (k = 1 is near Theorem Q's range, with one unit more)" should read as
  in `LSTAR-section.md`: **new is k ≥ 2 pairs with m ≥ 1 singles.** (Theorem B, 12-01, one block plus far singles, also covers k = 1.)
- Not covered by the gluing / Run theorems (addendum 17, UG): those lose the cross terms and cannot give the depth law for shapes with
  constant per-piece deficit; L* keeps the cross terms through 12.2 and the two gadgets.
- External: a quick alphaXiv search (topological degree, cyclic polytope, Bihan) finds only Bihan's arXiv:2610.29808 / 2611.34336 / 2610.06435, which
  pose the maximal-degree question and give the facet formula, nothing on half-space sets of a given cyclic shape; consistent with the project's
  earlier literature passes (11-29, 11-30, 12-01).

### 2.9 End-to-end relaxation (own encoder, `e2e_ref.py`, `logs/e2e_ref_k01.log`)
Maximum over all sign functions of the pair-together ordering average, with (R)+GP only on the unions of two pair windows:
V = 11 {0},(5,6) [the smallest L* instance, every point a window point]: f − k = 8, not exceeded, attained; V = 15 {0},(5,6): 14; V = 17 {0},(5,6),{11}
and {0},{5},(10,11): 21; V = 13 {0},{5},{9} and V = 15 {0},{5},{10} (k = 0): f attained, not exceeded; calibration V = 13 (0,1),(6,7): f − 2 = 12 with
relations, exceeded without (as 12.2 requires). These agree with the bundle's `e2e.log`. k = 2, m = 1 at V = 17 ({0},(5,6),(11,12), relations on the
two pair-window unions, 24 orderings): see the line appended at the end of this report (the run was still going when the report was written).

## 3. Stated more strongly than shown / inaccuracies (all fixable by wording)
1. CLAIMS §1: "New: k ≥ 1 with m ≥ 1" — k = 1 is Theorem Q⁺'s t = 0 case (2.8). Say "new: k ≥ 2 with m ≥ 1".
2. CLAIMS §2, single rows: sign of the region term in the first telescoping line (2.2).
3. CLAIMS §2, SA by computer: "share the brackets [z−1,z,y,x] and [z,z+1,y,x]" — six shared 4-sets (2.4b).
4. CLAIMS §2, Step 3: "all relations and gadget statements are invariant under χ ↦ −χ" — the potentials are not; not needed (2.6).
5. CLAIMS §3.5 / section text: "my own small RUP checker wrongly rejects them (a bug in that checker, not investigated)" — cause found: repeated
   literals in clauses (2.4c). The DRUP certificates are valid.
6. Minor: "54 placements" — fine, but the invariance is a one-line argument (2.4d), which the README should state rather than rely on sampling.
7. The theorem's hypotheses mention "uniform chirotopes with (R) (via Lemma A1-OM)"; the proof uses (R) and GP only on the 12-point unions of
   pair windows (and nothing for k ≤ 1). Not wrong, but see §4.

## 4. Stated more weakly than shown
- For k ≤ 1 no relation is used anywhere: the bound holds for the ordering average of every sign function, hence for every real map with nonzero
  brackets without (R) (that is Theorem Q⁺'s form).
- For every k the proof is a statement about the pair-together ordering average of any sign function satisfying (R) and GP on Win(P) ∪ Win(Q) for
  all pairs P ≠ Q (the family `e2e.py` tests); the uniform-chirotope-with-(R) hypothesis is only what makes the average equal to S_χ(U) (A1-OM).
- The bound is attained in that relaxation at V = 11, 15, 17 (k = 1) and V = 21 (k = 2, bundle): sharp at relaxation level for k ≤ 2 in the cases run.

## 5. Bonus: where SA's second unit lives (not needed for the verdict; `sa_explore.py`, `logs/sa_explore.log`)
- Simpler hand proof of the P-part ≤ 3: for a fan u ∈ P and an edge in Win(z), the partner twist flips every r^{(u)} and exactly one of g, h; the
  z-twist flips r^{(u)}_z and the g, h of the edges (z−1, z), (z, z+1) only. An *outer* slot ((z−2, z−1) or (z+1, z+2)) therefore depends on the partner
  state only and is nonzero in at most one of the two: ≤ 2 nonzero states out of 4. A *middle* slot ((z−1, z) or (z, z+1)) has r-pairs (+,−), (−,+),
  (+,+), (−,−) in the four states, one each, and in the (−,+) state exactly one of g, h differs from the (+,−) state, so it is nonzero in at most **one**
  of the four states. Hence the P-part ≤ (4·2 + 4·1)/4 = 3 per ordering, with no potential.
- Decomposition of the joint bound: max over all patterns of [z-part + the four middle slots] = 20 units (2.5 per ordering) on 22 brackets (brute force
  2^22, 1,440 maximisers), and the four outer slots ≤ 16 units; 20 + 16 = 36. So *all* of SA's two units sit in z's five slots plus P's four middle
  slots; the extra half unit beyond "z ≤ 2, middle ≤ 1" is already forced by z's slots together with the two middle slots of ONE fan (joint 18 < 16 + 4).
  A hand proof of "z-part + middle slots ≤ 5/2" on those 22 brackets would make SA entirely hand-proved; I did not find one in the time available.

## 6. Files (`referee-Lstar-2026-12-05.zip`, folder `ref/`)
`lemmam.py` (own Lemma M, degree, (A1)); `check_encoder.py` (bundle encoder vs mine); `gadgets.py` (own gadget builder, Lemma F, backends:
brute force / HiGHS MILP / CP-SAT); `placements.py`; `step2_partition.py`; `step3_algebra.py`; `own_cert.py` + `own_cert_SA_ge37.*`,
`own_cert_SS_ge13.*` (own CNF + DRUP proofs); `drupcheck.py` (own DRUP checker; modes ignore / unit-safe / honour); `e2e_ref.py`;
`sa_explore.py`; `logs/*.log`. Run from `ref/`: `python3 <script>` (needs numpy, scipy, sympy, python-sat, ortools).

## 7. Suggested next path
Publish L* as an addendum with the wording fixes of §3 (and a drat-trim run of all four certificates from the release folder). Then the natural
next steps, in order: (i) upgrade SA to a full hand proof via the 22-bracket statement of §5 (this would make everything but 12.2 hand-proved);
(ii) relax the spacing — gap 3 is the first open case (the end triples then overlap a neighbour's window, and 12.2's six-point windows touch);
(iii) blocks of length ≥ 3 mixed with pairs and singles, which the covering data (Covering 2.0 §8) say add nothing new to the random labelings, so
(ii) is the one that enlarges the covered set.
