# Batch 68: write-up review of Addendum 44 (n4-self-lune-9-64)

Draft: /home/claude/a44/n4-self-lune-9-64/ (README.md, code/, logs/, referee/). Published clone /home/claude/topological-degree-n3k3
(HEAD 76914e1) was read only. Its `git status` is clean. I did not edit the draft. I removed one `referee/scripts/__pycache__` that my own
spot-runs created, so the draft is back to its shipped state (`sha256sum -c` OK afterwards).

## Verdict: CONFIRMED WITH FIXES

The mathematics is correct as written. Every inequality and constant below was re-derived by hand, and it agrees with batch 67.
There are no mathematical errors. Five statements need fixing because they are wrong or too strong as worded (fixes 1–5). The rest are
precision, attribution and file-list fixes.

## What was checked

**Arithmetic (all exact).**
- Lemma 44.1 by hand: ∂S⁺ = (I₄+I₁)(j−1) + (I₁+I₂)(j); ∂S⁻ = −a_*∂S⁺ (using a(I₁)=I₃, a(I₂)=I₄); sums 2Γ−Γ̃, Γ̃−2aΓ,
  ΣC_j = Γ+aΓ−Γ̃; ½Σ∂W_j = Γ−aΓ (= Lemma 43.6). The flip Γ − ∂S_k⁺ gives the edges [p_{k−1},−p_k], [−p_k,p_{k+1}], which are
  short arcs. Γ̃ = −Σ(I₂+I₄) is (p₁,−p₂,p₃,…) with its antipode.
- Prop 44.3 follows from Cor 44.2 with lk(Γ₁,aΓ) = x.
- (I) uses |I(A, any part of P_j)| ≤ ½#(A∩P_j).
- (II): far crossings of Γ̃ with P_j number 2B_j, plus at most 8 near ones. Then ½Σ(2B_j+8) = 2b+4V, and 4V+24V = 28V.
- a+b ≤ ½V(V−4)+2V = V²/2.
- Theorem 44.5: x + (x−a/2) + (4x−2a) + (2x−a−b−14V) = 8x − 3.5a − b − 14V ≤ N₀ + 21V, so 8x ≤ N₀ + 3.5a + b + 35V. With
  N₀ = V²/2 − 1.5V: 8x ≤ 2.25V² + 33.5V, so **x ≤ 9V²/32 + 67V/16 (= 4.1875V)**. Exact.
- 7/24 version: 6x ≤ N₀ + 2.5a + 15V with a ≤ V²/2 gives x ≤ 7V²/24 + **9V/4** exactly (the draft's "2.3V" is a rounding-up of 2.25V).
- LP: the profile (9,1,2,2)/32 with b = 0, a = 1/2 meets (I) (16/32 = a, twice), (II) (2z − w̃ = 0) and (III) (16/32 = N₀/V²) with
  equality. The proof of Theorem 44.5 bounds x ≤ 9/32 at leading order, so 9/32 is the exact optimum (at leading order, with b ≥ 0).
- Theorem 44.7: 2x ≤ a + z ≤ a + b + w̃/2 + 14V. For V even, |2x − 2x′| ≤ a + b + O(V) needs no orientation choice. Prop 44.8:
  (V−s)²/4 + s(V−s) + s²/2 = V²/4 + sV/2 − s²/4.
- (Z) implies 1/8: correct, **provided the o(V²) in (Z) is uniform over all V-gons** (fix 3).

**Corollary 44.6 via Theorem 41.1.** A41 lines 55–59 state that D_max(V) ≤ κV² for every V, and that limsup D_max(V)/V² = κ, with
D_max taken over vertex maps on C(V,4) with all 4×4 minors nonzero. So κ ≤ 9/64 and |deg| ≤ 9V²/64 for every V, with no
lower-order term. The step is justified. The hypothesis of Theorem 44.5 (all minors nonzero) is the D_max setting. deg = ½lk(Γ,−Γ)
is A4 (n4-linking line 34).

**Cross-references.**
- A43: Lemma 43.4 (alternation, |I(A,W_j)| ≤ k_j/2), Lemma 43.6 (½Σ∂W_j = B − aB) and Theorem 43.5 (A ∩ (B ∪ aB) = ∅) exist as cited.
  A43's S³ lunes S₁, S₃ are both oriented with P_j, which matches the draft's S⁺, S⁻.
- A41: Theorem 41.1 as above.
- A38: U38(V) ≤ (3/20)V² + V/20 + 17/5 for every V ≥ 7 (its line 31). Matches.
- Folder names exist. The code imports `../../n4-stick-link-quarter/code/check_identities.py`, which exists.

**Code.** `python3 -I check_self_lune.py` (8.5 s) gives output **byte-identical** to logs/check_self_lune.log. 300 of 300 random
polygons were checked and none was skipped.

**Referee scripts.** I spot-ran four of them with `PYTHONPATH=. python3`, as the draft's §10 says:
- t2_classif.py: quotient rank 1 for V odd, 2 for V even, coefficient ½. Matches the report.
- t0_lk.py: 400 pairs, sign {1}.
- t1_ident.py 1 10 "[5,7,9]": identities hold, sign {1}.
- t6_lemma1_generalA.py: 200 A, all exact, flip pairs (lk change, I(A,S_k⁺)) of opposite sign, consistent with Γ − ∂S_k⁺.

All ran as shipped. **They do not run under `python3 -I`**, because -I ignores PYTHONPATH (ModuleNotFoundError: core). §10 correctly says
`PYTHONPATH=. python3 …`. Do not add -I there. A side note: each run writes `__pycache__` next to the scripts, and the main check writes
one into the sibling A43 `code/` folder (that one is gitignored in the repo).

**Extra check (mine).** On torus records V = 7…15 (selfq primitives, one perturbation), |I(Γ₁,S_j⁻)| = (V−3)/2 for every j, all of the
same sign. ½#(Γ₁∩P_j) alternates between (V−3)/2 and (V−1)/2. So the S⁻ terms are within 1 of maximal, not all exactly maximal (fix 4).

**U38 against ⌊9V²/64⌋** (using A38's own `u7_rate.py`, copied to /tmp):
- U38 is smaller for V ≤ 16 and for V = 18.
- They are equal at V = 17, 20 and 21.
- ⌊9V²/64⌋ is smaller at V = 19 and at every V from 22 to 3000 (for example V = 25: 87 against 90).

**Files.** `sha256sum -c SHA256SUMS`: all 22 OK. The folder holds 23 files, the 22 listed plus SHA256SUMS. Nothing sensitive was found
(no names, e-mail addresses or tokens). The only machine path is `/home/claude/review67/work/` on line 3 of REPORT-batch67.md
(fix 13).

**Literature.** J. Viro, arXiv math/0405364:
- The abstract page lists no journal reference, and a web search found none.
- The PDF's first page says the paper "appeared in 1998 as a preprint of Mathematics Department Uppsala University", U.U.D.M. Report
  1998:29.
- The paper defines the self-linking coefficient as **the linking number of the two lifts**, so x = sl(γ), not twice it. This agrees
  with A4 §7.

Pohl (1968) and Montesinos Amilibia–Nuño Ballesteros (math/9906015) are cited exactly as in A43 §6.

## Fixes, ranked by severity

**1 (medium, factual error). §8, the self-linking normalisation and journal reference.**
- Problem: "(twice)" contradicts J. Viro's definition and A4 §7.
- Problem: "J. Knot Theory Ramifications 16, 2007" could not be verified. arXiv lists no journal reference.

Replace "Γ ∪ −Γ is the lift of a polygon γ in ℝP³, and x is (twice) its self-linking in the sense of J. Viro (Drobotukhina), arXiv
math/0405364 (J. Knot Theory Ramifications 16, 2007). On that reading, z is the projective linking of γ with the complementary polygon
γ′ on the same lines." with:

> Γ ∪ −Γ is the lift of a polygon γ in ℝP³, and x is its self-linking coefficient sl(γ) in the sense of J. Viro (Drobotukhina),
> *Linking number in a projective space as the degree of a map*, arXiv math/0405364 (Uppsala U.U.D.M. Report 1998:29), §6: the linking
> number of the two lifts (as in the fourth addendum, §7). Fable reads z, after a small perturbation (γ and the alternated polygon γ′
> share every second vertex), as a projective linking number of γ with γ′. We have not checked that reading. For V odd, γ′ is not
> null-homologous in ℝP³.

**2 (medium, factual error). §4, the comparison after Corollary 44.6.**
- V = 18 and V = 20 are open (A40).
- U38 is itself better than ⌊9V²/64⌋ at V ≤ 16 and V = 18.

Replace "The constant improves the thirty-eighth addendum's 3/20 (its bound U38(V) ≤ (3/20)V² + V/20 + 17/5); for V ≤ 21 the exact
maxima of the thirty-ninth and fortieth addenda are of course better." with:

> The constant improves the thirty-eighth addendum's 3/20 (its bound U38(V) ≤ (3/20)V² + V/20 + 17/5). At a fixed V, ⌊9V²/64⌋ is below
> U38(V) at V = 19 and at every V from 22 to 3000 (checked with that addendum's `u7_rate.py`; for example V = 25: 87 against 90). It
> equals U38(V) at V = 17, 20 and 21, and is weaker at V ≤ 16 and V = 18. Where the exact maximum is known (V ≤ 17 and V = 19, 21; the
> thirty-ninth and fortieth addenda), that is of course better. At the open values V = 18 and 20 the best proved bounds remain 44 (U38)
> and 56.

**3 (medium, overclaim). Uniformity in (Z), and "+o(V²)" in §5.**
- In "In one paragraph", item 3, replace "**The constant 1/8 now follows from one inequality, (Z): z ≤ ½·Σ_j B_j + o(V²)**" with
  "**The constant 1/8 now follows from one inequality, (Z): z ≤ ½·Σ_j B_j + o(V²) for every V-gon, with the o(V²) uniform in Γ**".
- In §5, replace "(Z)   z ≤ b + o(V²),   i.e.   lk(Γ₁, Γ̃) ≤ ½·Σ_j B_j + o(V²)   (orientation with x ≥ 0)." with
  "(Z)   z ≤ b + ε(V)·V² for every closed geodesic V-gon Γ (all 4 × 4 minors nonzero, orientation with x ≥ 0), where ε(V) → 0 does
  not depend on Γ; that is, lk(Γ₁, Γ̃) ≤ ½·Σ_j B_j + o(V²) uniformly."
- In §5, replace "So the bound V²/4 (that is, 1/8 for the degree) holds for every Γ whose alternated polygon has self-linking
  w̃ ≤ o(V²). That includes the torus records." with "So x ≤ V²/4 + o(V²) (that is, 1/8 for the degree) holds for every family of
  polygons Γ whose alternated polygons have w̃ ≤ o(V²). That includes the torus records, where |w̃| ≤ 5 in our runs."

**4 (low–medium, overstated). §2, after Prop 44.3.** Replace "The lune S_j⁻ touches Γ only at the corner p_j, from the opposite sector,
so the shared vertices cause no difficulty. Unlike Theorem 43.5 with a push-off, the first identity is sharp on the records: every S_j⁻
term is maximal there and z = −(V−3)/2 (§6)." with:

> The two edges of Γ at p_j meet S_j⁻ only at its corner p_j, from the opposite sector, so the shared vertices cause no difficulty.
> Unlike Theorem 43.5 with a push-off, the first identity is nearly sharp on the records (V odd). There z = −(V−3)/2 (§6), and every
> term has |I(Γ₁, S_j⁻)| = (V−3)/2 with the same sign, within 1 of its bound ½·#(Γ₁ ∩ P_j). So |2x − z| = V(V−3)/2 = a − O(V).

**5 (low–medium, inconsistent notation). §1, orientation of S_j⁻.** The notation says "S_j⁻ = a(S_j⁺)", but the proof of Lemma 44.1
says "S_j⁻ = −a(S_j⁺)". Also, "Both are oriented so that ∂S_j⁺ …" describes only S_j⁺. Replace the two sub-bullets with:

> - S_j⁻ is the lune a(S_j⁺), with corner sector (−u, −v) at −p_j.
> - Both are oriented as P_j (so ∂S_j⁺ runs in along C_{j−1} and out along C_j). Since a reverses the orientation of P_j, as oriented
>   2-chains S_j⁻ = −a_*(S_j⁺).

Then in the proof of Lemma 44.1, write "S_j⁻ = −a_*(S_j⁺)".

**6 (low, attribution). §9.** Fable proposed the profile (9,1,2,2)·V²/32 and its equality in (I), (II) and (III) (reply §6, "the honest
obstruction, at LP level"). The referee checked it, and together with the proof this makes 9/32 the exact optimum. Replace "The explicit
constants (3V, 12V, 6V, 21V, 28V, 67/16), the observation that 9/32 is the optimum of the method, and the corrections in §7 are the
batch-67 referee's." with:

> The explicit constants (3V, 12V, 6V, 21V, 28V, 67/16), the step from κ ≤ 9/64 to the bound for every V through Theorem 41.1, and
> the corrections in §7 are the batch-67 referee's. The extremal profile (9, 1, 2, 2)·V²/32 is Fable's. The referee checked that it
> meets every constraint with equality, so 9/32 is the optimum of the method.

In §4, also replace "It is attained by the profile" with "It is attained by Fable's profile".

**7 (low, a pointer with nothing behind it). §1, "by at most O(V) (§3)".** §3 does not say this. After the table in Lemma 44.4, add:

> The type totals are computed from the unperturbed circles C_i, so they do not depend on the perturbations. Hence two choices of
> perturbation change y, z and w̃ by at most 6V, 12V and 24V respectively.

**8 (low, LP statement precision). §4, "This method stops at 9/32."** Replace "Over the constraints (I), (II), (III) and a + b ≤ V²/2,
the largest possible x/V² is exactly 9/32." with "To leading order (O(V) terms dropped), over the constraints (I), (II), (III),
a + b ≤ V²/2 and a, b ≥ 0, the largest possible x/V² is exactly 9/32."

**9 (low). The 7/24 constant.** Replace "x ≤ (7/24)V² + 2.3V" with "x ≤ (7/24)V² + (9/4)V (from 6x ≤ N₀ + 2.5a + 15V and a ≤ V²/2)".

**10 (low, hypotheses). Corollary 44.6 and "In one paragraph", item 1.**
- Item 1: after "the topological degree is at most (9/64)·V², for every V", add "(vertex maps with all 4 × 4 minors nonzero, the
  setting of Theorem 41.1; a map in general position on the facets reduces to this by a small perturbation, which does not change the
  degree)".
- In the proof of Cor 44.6, replace "D_max(V) = ½·max|lk(Γ,−Γ)|" with "D_max(V) = ½·max|lk(Γ,−Γ)| (fourth addendum; the maximum is
  over the polygons of vertex maps with all 4 × 4 minors nonzero)".

**11 (low). Corollary 44.2.**
- Replace "For a polygon A in general position:" with "For a closed polygon A that misses every circle C_j and has no vertex on any
  P_j:".
- Replace "This is the alternation of Lemma 43.4." with "This is the alternation argument of Lemma 43.4, which applies to any part of
  P_j (a lune, a double lune, or a hemisphere bounded by C_j)."

**12 (low, notation clashes).**
- Lemma 44.4: "unique points x ∈ C_i and y ∈ C_j" reuses x and y. Replace with "unique points q ∈ C_i and q′ ∈ C_j with c on the open
  short arc qq′".
- §7: the screw parameters (a,b) clash with a (both the antipodal map and the budget) and with b. Replace "p_k = (e^{2πiak/V},
  e^{2πibk/V}) hold only for b = a − 1. For example, V = 21 with (a,b) = (5,3)" with "p_k = (e^{2πiαk/V}, e^{2πiβk/V}) hold only for
  β = α − 1. For example, V = 21 with (α,β) = (5,3)". The fourth addendum's (p, q) cannot be used here, because p_k are the vertices.
- §1, after the definition of a: add "(Here a is a number; aΓ always means the antipodal map applied to Γ.)"

**13 (low, files). §10 and referee/.**
- Replace the `referee/scripts/` row with: "the referee's code, run scripts and logs: `core.py` primitives, `selfq.py` (all quantities
  of one polygon), `t0_lk.py`, `t1_ident.py`, `t2_classif.py`, `t3_families.py`, `t4_climb.py`, `t5_even_propC.py`,
  `t6_lemma1_generalA.py`; `runA.sh`, `runB.sh` (the hill climbs); logs `climbA.log`, `climbB.log`, `t1_big.log`, `t1_seed2–4.log`,
  `t3_screw.log`. Run from `referee/scripts/` with `PYTHONPATH=. python3 …` (not with `-I`, which ignores PYTHONPATH)."
- Add a line in §9 or §10, as in A41 §7: "The report keeps the referee's working path (/home/claude/review67/work/ is
  `referee/scripts/` here)."

**14 (low, wording consistency).** §5 and §8 use "complementary polygon" (Fable's term), while the rest of the draft says "alternated
polygon". Use "alternated polygon" throughout. §5's last bullet already uses Γ′ correctly.

**15 (housekeeping).** After the fixes, change the status line to "Write-up review: batch 68 (CONFIRMED WITH FIXES, applied)" and the
§9 row to "Batch 68 (write-up review) | this README, code, logs, referee scripts (spot-run) | CONFIRMED WITH FIXES (applied)".
Regenerate SHA256SUMS.

## Proposed text for the published repository

**Top-level README, a "New" paragraph, placed above the forty-third:**

> **New (2026-12-19, forty-fourth addendum): the constant 9/64.** On a cyclic 4-polytope with V vertices the topological degree is at
> most (9/64)·V² for every V. This improves the constant 3/20 of the thirty-eighth addendum (9/64 ≈ 0.1406); the conjectured constant
> is 1/8 = 8/64. The degree is half the linking number of a V-gon Γ on S³ with its antipode. Writing that linking number through the
> lunes at the vertices of Γ leaves one correction term z, the linking of Γ with its "alternated" polygon (p₁, −p₂, p₃, …). Counting
> edge pairs from one apex then gives |lk(Γ,−Γ)| ≤ (9/32)V² + (67/16)V. Theorem 41.1 removes the lower-order term. 9/32 is the limit of
> this method. The constant 1/8 would follow from one inequality, z ≤ ½·Σ_j B_j + o(V²) uniformly in Γ. It holds on every polygon we
> tested and is open. At a fixed V the new bound is smaller than U38(V) at V = 19 and from V = 22 on (checked to 3000). Cold-reviewed
> with the referee's own code, write-up reviewed. See [n4-self-lune-9-64/](n4-self-lune-9-64/README.md).

**A38 (n4-heptagon-rate/README.md),** directly under the Status block:

> *(Update 2026-12-19: the constant 3/20 is superseded. The forty-fourth addendum proves |deg| ≤ (9/64)V² ≈ 0.1406·V² for every V, by
> a different method (lune identities on S³); see [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md). U38(V) remains the better
> bound for V ≤ 16 and V = 18, and equals ⌊9V²/64⌋ at V = 17, 20 and 21. The statement that 3/20 is the best constant for heptagon
> blocks (§5) is unaffected.)*

**A41 (n4-two-polygon-bound/README.md):**
- Item 1, after "3/20 is the best proved, [n4-heptagon-rate/](../n4-heptagon-rate/README.md))", add: " *(Update 2026-12-19: now
  κ ≤ 9/64, [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md).)*"
- In Theorem 41.1, after "and the proved bound gives κ ≤ 3/20.", add: " *(Update 2026-12-19: the forty-fourth addendum gives
  κ ≤ 9/64, and with this theorem |deg| ≤ (9/64)V² for every V; [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md).)*"
- Line 22, "both are weaker than the proved 3/20": append " (and than the 9/64 of the forty-fourth addendum)".

**A43 (n4-stick-link-quarter/README.md),** at the end of the bullet "Shared vertices, and c = c′":

> *(Update 2026-12-19: the self case c = c′ is partly handled in the forty-fourth addendum,
> [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md). Writing lk(Γ,−Γ) through the single lunes S_j^± avoids the push-off
> ambiguity, up to one term z = lk(Γ₁, Γ̃) with the alternated polygon. Together with an apex count this gives
> |lk(Γ,−Γ)| ≤ (9/32)V² + O(V), hence κ ≤ 9/64. (B), and the constant 1/8, remain open.)*

**A39 and A40.** These also state "the best bound proved for every V is U38(V) …" (A39 line 100, A40 line 95). Append to each:

> *(Update 2026-12-19: now min(U38(V), ⌊9V²/64⌋); the second is smaller at V = 19 and from V = 22 on (checked to 3000);
> [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md).)*
