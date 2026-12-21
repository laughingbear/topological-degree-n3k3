# Batch 90 cold review: the moment polygon M_V, its transfer to R_V*, the general screw, N, O

The referee came to this cold. All numbers come from my own code in `rev/`. Nothing outside /home/claude/review90 was modified.

## Conventions and code

- Vertex j = 1..V of screw(V; a, b) is C_{a,b}(2πj/V) = (cos aθ, sin aθ, cos bθ, sin bθ), with θ = 2πj/V.
- H = even labels and Q = odd labels. Γ* negates the odd labels. This is the same convention as batch 89.
- lk(K, L) = I(K, cone_c(L)). At a crossing of arc q0→q1 with cone(c, l_k, l_{k+1}), the sign is sg det(c, l_k, l_{k+1}, q1).
  This is the batch-89 convention. On it the Hopf polygon pair gives +1, and the record screws have x > 0.

**`rev/lkd.c` + `rev/lkw.py`: certified floating point on the exact (irrational) screws.**
- Every vertex carries an exact identifier (2aj mod 2V, 2bj mod 2V). Coincidences P_i = ±P_k are therefore decided exactly,
  in integers.
- The only exact zeros of det(c, l_k, l_{k+1}, q) that are allowed are the structural ones, q = −l_k or q = −l_{k+1}. These are
  treated as in batch 89: an endpoint lying outside the closed triangle, or the arc [−b, −c] against cone(c, b, c).
- Any other quantity that comes out below the threshold (10⁻¹⁰, against an a-priori rounding error under 10⁻¹⁴ for these unit
  vectors in long double) raises DEG. So does any vertex coincidence between the two curves.
- A value is accepted only if two independent random cone points give it with no flag.
- So "x = 2" below means: certified, with the exact polygons disjoint. "undefined" means the curves touch (DEG every time).

**Cross-checks:**
- 150 random integer polygons against the batch-89 exact-integer `core89.py`, for x and x₂: 0 mismatches.
- Rounded M_V (scale 10⁶) through `core89.py` (`rev/cross89.log`): x = 2, x₂ = 4, σ = 4 wherever these are defined, and Deg for
  σ at V = 8.
- Perturbed polygons use random noise η = 10⁻⁶ and the same certified code (`lkw.perturbed`).

## Verdicts

| Claim | Verdict |
|---|---|
| K1 | **PROVED**. True for every V ≥ 5; the thresholds are not sharp |
| K2 | **PROVED**. True for every even V ≥ 8 |
| K3 | **PROVED**. True for every even V ≥ 10 |
| L | **PROVED** (for even V ≥ 8 in fact) |
| M | General **Theorem S PROVED** (below); M-a **partly correct**; the full scan patterns are **observed only**; x(R_V) **UNCLEAR** (not proved) |
| N | **PROVED** as an implication. The condition is a priori strictly stronger than the conclusion; it is not a tautology |
| O | **PROVED**, given batch-89's cabling lemma (its proof sketch is sound; I did not re-run it) |

## K. Line-by-line check of the authors' proof

**Step 1. Correct.**
- A point of the chord from C(φ) to C(φ+s) is (1−u)C(φ) + uC(φ+s).
- Its z₁ = (1−u)e^{iφ} + u e^{i(φ+s)}/√2 lies in the closed sector [φ, φ+s]. This sector is pointed because s < π, so z₁ ≠ 0.
- Its z₂ lies in [2φ, 2φ+2s], which is pointed because 2s < π.
- A convex combination of a chord point and an arc point again has z₁ and z₂ in the same closed pointed sectors. These are
  convex cones without 0, so the combination never passes through the origin, and renormalising is legitimate.
- Endpoints are fixed if both edges are parametrised from C(φ) to C(φ+s).
- Extra fact, needed below: for u ∈ (0, 1), both arguments are strictly inside their open sectors. So the boundary arguments are
  attained only at the two vertices, at every time of the homotopy.

**Step 2. Correct.**
- Both conditions are as stated.
- d ∈ [−t, s] mod 2π gives 2d ∈ [−2t, 2s] mod 2π.
- Two closed arcs of length L = 2(s + t), with centres π apart, are disjoint mod 2π iff L < π.
- The thresholds are V > 12 (s = 2π/V, t = 4π/V), V > 8 and V > 16.
- The condition 2t < π for the AH sectors is implied: V > 8 for M vs AH, V > 16 for H vs AH.

**Edge-by-edge comparison suffices.** The homotopy sends every edge e of M, at all times, into its sector set W_e. It sends
every edge f of AH into A·W'_f, using the antipodal image of H's own homotopy, which ends at AC. If W_e ∩ AW'_f = ∅ for every
pair (e, f), the two moving curves are disjoint at every time, even though both move. This is a link homotopy, so lk is
unchanged.

**Step 3. Correct.**
- The edges of H join consecutive even labels with step 4π/V, including the wrap-around edge. So H is carried onto C traversed
  once, in increasing θ.
- The same holds for Q, whose vertices are C(2π(2j+1)/V). The odd offset changes nothing.
- M is carried onto C traversed once.

**Step 4. Correct.**
- AC = {(e^{iα}, e^{iβ})/√2 : β ≡ 2α − π} is disjoint from C, which has β ≡ 2α.
- Push AC radially into the open solid torus {|z₁| < |z₂|}. That solid torus lies in the complement of C, since C is on
  |z₁| = |z₂|. There the pushed curve retracts onto the core z₁ = 0 with degree 2 (the β-winding).
- lk(C, core) = ±(winding of arg z₁ along C) = ±1.
- So |lk(C, AC)| = 2.

**Sign consistency. Confirmed.**
- x(M), lk(M, AH), lk(M, AQ), x(H) and x(Q) are all carried to the single number lk(C, AC), with every curve traversed in
  increasing θ. So they all have the same sign, and "x = 2, x₂ = 4, σ = 4" holds in one orientation.
- In the batch-89 convention the sign is **+**. Certified: x(M_V) = +2, lk(M, AH) = lk(M, AQ) = +2, x(H) = x(Q) = +2.

### The thresholds are sufficient, not sharp

Two refinements, both proved.

**(a) Open sectors.**
- By the extra fact in Step 1, if two edges' arg-intervals only *touch* in one coordinate, a common point would have to be a
  vertex of both edges, that is, a vertex of M equal to a vertex of AH.
- That is impossible here, since C ∩ AC = ∅.
- So only *open* overlap in both coordinates matters. At V = 8, 12, 16 the closed intervals touch only at endpoints. Hence K1
  holds for V ≥ 8, K2 for V ≥ 12 and K3 for V ≥ 16.

**(b) Lattice.**
- d is not a free real number: d ∈ π + (2π/V)·Z.
- Checking only the lattice values of d (an exact integer test, `rev/crit.py`) proves:
  - x(M_V) = 2 for V ≥ 6;
  - x₂(M_V) = 4 for even V ≥ 10;
  - σ(M_V) = 4 for even V ≥ 12.

**Remaining small cases, by certified computation** (`rev/kM.log`):

| V | x(M_V) | x₂(M_V) | σ(M_V) |
|---|---|---|---|
| 3, 4 | undefined (M meets AM) | undefined at V = 4 | undefined at V = 4 |
| 5 | **2** | – | – |
| 6 | 2 | undefined (M meets AH) | undefined |
| 8 | 2 | **4** (lk(M, AH) = lk(M, AQ) = 2) | undefined (H = M_4 meets AH) |
| 10 | 2 | 4 | **4** |
| every V up to 40 | 2 | 4 | 4 |

Two identities, both exact:
- H(M_V) = M_{V/2}.
- Q(M_V) = U·M_{V/2}, where U = diag(e^{iα}, e^{2iα}) is a unitary isotopic to the identity through maps commuting with A.

Hence σ(M_V) = 2x(M_{V/2}), and K3 is K1 at V/2.

**Corrected statement (proved: proof plus certified computation):**
- x(M_V) = 2 for every V ≥ 5. It is undefined for V = 3, 4.
- x₂(M_V) = 4 for every even V ≥ 8. It is undefined for V = 4, 6.
- σ(M_V) = 4 for every even V ≥ 10. It is undefined for V = 4, 6, 8.
- All are + in the batch-89 orientation.

This is consistent with the earlier certified values (x₂ at V = 10 and 12; σ at V = 10..16; σ undefined at V = 8).

## L. Transfer to R_V*

**PROVED.**
- (−1)^j e^{i(V/2−1)θ_j} = e^{−iθ_j} and (−1)^j e^{i(V/2−2)θ_j} = e^{−2iθ_j}. So R_V* = conj(M_V) vertex by vertex, with the
  same labels. Checked numerically too.
- Conjugation is diag(1, −1, 1, −1), with det +1. It commutes with A and with taking halves. So lk is preserved, and
  x₂(R_V*) computed with R_V*'s own halves equals x₂(M_V).
- Hence x(R_V*) = 2 and x₂(R_V*) = 4 for every even V ≥ 8 (K plus computation). This is certified at V = 8..40.
- The claim for small perturbations is correct: lk is locally constant on pairs of disjoint curves.

**Bonus (proved).** The halves of R_V are H(M̄) and A·Q(M̄), and x(AK) = x(K). So σ(R_V) = σ(M_V) = 4 for even V ≥ 10.

## M. General screws

### Theorem S (proved here)

Setting:
- Let V ≥ 3, a, b ∈ Z, P = P(V; a, b) the polygon through C_{a,b}(2πj/V), and h = 2π/V.
- (a, b) may be replaced by any (a + kV, b + lV); use the representatives with |a|, |b| < V/2.

Criterion:
- Put D(m) = a·m + V/2.
- For an edge of step p·h of K against an edge of step q·h of AL, the open arg-intervals in coordinate a overlap iff
  D(m) mod V lies in the open interval between −qa and pa. Here m is the index difference.
- The same holds in coordinate b. Coordinates with frequency 0 never meet, because z is constant at +1/√2 against −1/√2.

(i) **x.** If |a|, |b| < V/2 and no m ∈ Z/V gives an open overlap in both coordinates (p = q = 1), then P ∩ AP = ∅ and
x(P) = ab.

(ii) **x₂.** Let V be even with |a|, |b| < V/4. If no m ∈ Z/V gives an open overlap in both coordinates (p = 1, q = 2), then P is
disjoint from AH ∪ AQ and x₂(P) = 2ab.

(iii) **σ.** Let V be even with |a|, |b| < V/4. If no even m gives an open overlap (p = q = 2), then σ(P) = 2ab. Moreover,
σ(P) = 2x(P(V/2; a, b)) whenever H ∩ AH = ∅, without any criterion.

The sign is that of the batch-89 convention. A vertex coincidence would put D(m) ≡ 0 in both coordinates, so the open criterion
excludes it automatically.

**Proof.**
- Steps 1 to 3 as in K, with the sector widths |a|ph and |b|ph < π, together with the open-sector refinement (a).
- Step 4, general (M-b):
  - Let g = gcd(a, b), a = ga′, b = gb′.
  - If a′ and b′ are not both odd, C_{a′,b′} and AC_{a′,b′} are disjoint parallel (a′, b′) curves on the Clifford torus.
  - The same pushing argument gives lk = (winding of z₁)·(winding of z₂) = a′b′. This also holds with signs: conjugating one
    coordinate is orientation-reversing and flips the sign of exactly one of a′, b′.
  - C_{a,b} is C_{a′,b′} traversed g times, so lk(C_{a,b}, AC_{a,b}) = g²a′b′ = **ab**.
  - If a′ and b′ are both odd, C = AC as sets. The criterion then fails automatically, because the limit curves would meet.

**Tested** (`rev/extra.log`): every V = 5..41 (odd and even), every |a| < |b| < V/2 with a ≠ 0, both signs. The criterion passes
for:
- x: 1296 cases, including 448 with gcd > 1 and 648 of mixed sign;
- x₂: 276 cases;
- σ: 196 cases.

There were **0 violations**. Every value was certified exactly and was equal to ab, 2ab and 2ab respectively.

**Record screw.** For x(R_V) = (V/2 − 1)(V/2 − 2) Theorem S says nothing. The representatives are (V/2 − 1, V/2 − 2), and the
open interval (−(V/2−1), V/2−1) mod V misses only one residue, so the criterion fails already at m = 1. No choice of
representatives helps, since these are minimal.

### M-a

**Correct parts.**
- **The set criterion is proved.** C_{r,s} = AC_{r,s} as sets ⇔ ∃δ with rδ ≡ sδ ≡ π (mod 2π) ⇔ v₂(r) = v₂(s).
  - Write r = gr′ and s = gs′. Then δ = πu/r with u odd, and su/r is an odd integer iff r′ and s′ are both odd.
  - "Same v₂ ⇒ s − r even" holds. The converse is false: (2, 4) has s − r even and different v₂.
- **The polygon statement is correct as an iff for vertex coincidence.** P meets AP at a vertex ⇔ ∃m: rm ≡ sm ≡ V/2 (mod V)
  ⇔ an admissible δ lies in (2π/V)Z. This forces v₂(r) = v₂(s) < v₂(V) (proved: v₂(rm) = v₂(V) − 1).

**Incorrect part: same v₂ does not mean "decided by the perturbation".**
- Same v₂ alone does **not** make x "decided by the perturbation". If there is no vertex coincidence, the exact polygon was
  disjoint from AP in every case I computed. Its x is defined and stable under perturbation; there is just no torus value to
  compare it with.
- Examples (exact and stable):

| screw | x | rs |
|---|---|---|
| (14; 2, 6) | −16 | 12 |
| (18; 2, 6) | −24 | 12 |
| (22; 2, 6) | −32 | 12 |
| (22; 2, 10) | −24 | 20 |
| (22; 6, 10) | 16 | 60 |

- The authors' stable counterexamples (26; 2, 6) and (30; 2, 6) are of this non-coincident kind: v₂(V) = 1 = v₂(r), so no
  coincidence is possible. They are stable for that reason, not "perturbation-decided".

### Family computation

The family is V = 12..24 even and 1 ≤ r < s < V/2: 210 screws (`rev/family.json`, `rev/analyze.log`, `rev/analyze2.log`). Exact
values are certified; perturbed values use 4 perturbations each.

**x against rs.** It holds on 141/210 screws. The failures split as follows.

| Kind of screw | Count | Behaviour |
|---|---|---|
| same v₂, vertex coincidence | 58 | exact undefined, perturbation-unstable |
| same v₂, no coincidence | 5 | stable, x ≠ rs |
| different v₂ | 6 | stable, x ≠ rs |

- The 58 coincident screws are exactly the screws with x undefined.
- The 6 different-v₂ failures are (18; 5, 8), (20; 4, 9), (22; 3, 10), (22; 7, 10), (24; 7, 10), (24; 8, 11). All have s − r
  odd and s ≥ V/2 − 2. This fits "sectors too wide"; I have no proof of a sharp width bound.
- **Adjacent screws (r, r+1): 49/49 have x = rs.** Theorem S proves 14 of these 49. The rest is observation only.
- Theorem S passes on 50 screws, all of which agree with rs. Of the 91 screws where the criterion fails but x = rs, nothing is
  proved.

**x₂ against 2rs.**
- For s < V/4 (39 screws), x₂ = 2rs holds on all 29 with different v₂ (Theorem S proves 15 of them). The 10 failures are
  exactly the same-v₂ coincident screws, which are undefined and unstable.
- So in this family, "mostly s − r even" sharpens to "exactly the same-v₂ coincident screws".
- For s ≥ V/4, 2rs is not the right target. The halves sample C_{r′,s′} with the reductions mod V/2, which is a different torus
  curve. 16 screws with different v₂ have x₂ undefined, and their half-representatives have equal v₂.

**Twisted side.** Γ* = P(V; r + V/2, s + V/2), so the prediction is x* = (V/2 − r)(V/2 − s). The pattern is exactly the mirror of
the untwisted one: x* holds on 141/210 screws, and the criterion passes on 50 screws, always correctly.

I cannot reproduce the authors' counts (445 screws, 160 failures; 65 of 90) because their family is not specified.

### Record screw R_V

**Certified data, V = 8..40 even** (`rev/recR.log`):
- x(R_V) = (V/2 − 1)(V/2 − 2);
- x₂(R_V) = 4 − V;
- σ = 4 (from V = 10);
- λ = x₂ − x₂* = −V.

**The λ route is not tractable as stated.**
- x₂(R_V) = 4 − V is equivalent to λ = −V, because x₂(R_V*) = 4 is now proved.
- But λ is only defined as a sum, as the difference of two well-defined linking numbers. The per-sphere λ_j need a generic
  perturbation, and batch 89 found the per-sphere data undefined on the exact screw.
- A symmetric (cyclic-invariant) perturbation stays non-generic. A generic one breaks the symmetry that would make "every λ_j
  = −1" provable.
- A direct route looks more promising. With M̄ = conj M, x₂(R) = lk(R, A·H(M̄)) + lk(R, Q(M̄)), where R alternates between C̄ and
  AC̄. By Theorem S, H(M̄) and Q(M̄) are homotopic to C̄, but not in the complement of R. So this too is open.
- x(R_V) remains computation only.

## N

**PROVED** as an implication.
- Fix ε with δ(ε) defined and V ≥ V₀(ε) even.
- If x ≥ (¼ − ε)V², then 2x ≤ V²/2 + V/2 + x₂(Γ*) ≤ V²/2 + V/2 + δ(ε)V², so x ≤ V²/4 + V/4 + δ(ε)V²/2.
- Otherwise x < V²/4.
- Given η > 0, choose ε with δ(ε) < η. For V ≥ V₀(ε), max x ≤ (¼ + η)V² + V/4, so deg = x/2 ≤ (1/8 + o(1))V².
- For |deg|, apply the hypothesis to mirrors. The hypothesis quantifies over all generic Γ, a mirror-closed class.

Quantifiers:
- V₀ may depend on ε.
- Only an upper bound on x₂(Γ*) is used.
- It suffices that inf_ε δ(ε) = 0, along any sequence.

**Stronger, weaker or equivalent?**
- Not a tautology.
- The conclusion does not imply the condition by any known inequality. Only the lower bound x₂* ≥ 2x − V²/2 − V/2 (H3) is known,
  and nothing bounds x₂* above for near-maximisers.
- So the condition is a priori strictly stronger. It is consistent with the screws, where x₂* = 4.
- Odd V follows from x_max(V) ≤ x_max(V+1).

## O

**PROVED.**
- (⇐) The exact statement implies the asymptotic one for every even V, and (J_α) only concerns even V, since x₂* needs halves.
- (⇒) Suppose a generic even-V₀ polygon Γ had |x + αx₂*| = V₀²/4 + c with c > 0.
  - Its m-cable (perturbed, hence generic) has V = mV₀ and value m²(V₀²/4 + c) = V²/4 + (c/V₀²)V².
  - That contradicts o(V²) along V = mV₀.
- This rests on the batch-89 cabling lemma: for V₀ even, label parity is constant along strands, so (Γ_m)* = (Γ*)_m and the
  halves of Γ_m are cables of the halves. Then multiplication by m² follows by homology in disjoint thin tubes. The sketch is
  sound and batch-89 checked it exactly; I did not re-run it.
- Even V₀ is essential for the parity argument.
- The equality case V²/4 is allowed (batch-89's P attains it at α = 2), so the exact form cannot be made strict.

## Compute and limits

- Everything ran in under 10 s of CPU.
- The certification is by floating point with an explicit error margin and exact structural identifiers. It is not exact
  algebraic arithmetic. Independent cross-checks are core89 on rounded M_V and 150 random polygons.
- Not checked:
  - the authors' scan family;
  - cabling (not re-run);
  - any sharp theorem beyond Theorem S for the 91 + 14 + 35 cases that hold but are unproved.

## Do not build on

- The thresholds V > 8, 12, 16 as the true range. The true range is V ≥ 5 / 8 / 10, with V = 3, 4 / 4, 6 / 4, 6, 8 undefined.
- "Same v₂ ⇒ x decided by the perturbation". That holds only with vertex coincidence (rm ≡ sm ≡ V/2 mod V). Otherwise the screw
  is stable and simply has no torus value.
- "x = rs on all adjacent screws" as a theorem. It is proved only where Theorem S passes (14 of 49 in V = 12..24).
- "x₂ = 2rs" for s ≥ V/4. That is the wrong target: the halves sample a different torus curve.
- x(R_V) = (V/2 − 1)(V/2 − 2) and x₂(R_V) = 4 − V. Both are computation only (certified for V ≤ 40). The per-sphere λ route is not
  available on the exact screw.
- N's condition read as equivalent to the conclusion. It is only sufficient.

## Files (rev/)

- lkd.c and lkw.py: certified lk.
- test0.py: calibration and core89 agreement.
- kM.py (+ kM.log): M_V for V = 3..40, and R_V.
- cross89.py (+ .log).
- crit.py: Theorem S criterion.
- family.py (+ family.json), analyze.py and analyze2.py (+ logs).
- extra.py (+ .log): Theorem S test over V = 5..41.
- recR.py (+ .log).
