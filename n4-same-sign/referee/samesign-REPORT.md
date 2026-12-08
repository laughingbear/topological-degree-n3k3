# Cold review: same-sign maps on C(V,4), exact D(V) + mixed-sign probes (doc of 2026-12-06)

Referee: Fable 5.1, cold (did not see how the results were found). Ran `insertion_check.py` (216 insertions, 0 failures,
10 s) and `p230_single_vertex.py` (1 m 47 s; every number in section 8 reproduced, plus the V = 12 first-r-rows line, which
the shipped script omits). Wrote `referee_checks.py` (attached) for what the shipped checks do not test.

## A. Section 1b — the even-V insertion proof. Verdict: **CORRECT, with two FIXABLE gaps in the text (steps 2 and 4).**

**Steps 1–2 (sign claims, labels, eps, wrap-around).** The determinant expansions are right: with C_N = (C_j + C_{j+1})/2 + δg,
det(C_j, C_N, C_k, C_{k+1}) = ½ det(C_j, C_{j+1}, C_k, C_{k+1}) + O(δ), same for {N, j+1, k, k+1}; and the list is complete
(every facet through N is {j, N, k, k+1}, {N, j+1, k, k+1}, or one of the two step-3 facets). The eps bookkeeping is right but
under-argued: eps is only defined up to a global sign by coherence, so "same eps" for the common facets needs the remark
that the common facets of ∂C(V',4) and ∂C(V,4) share the same triangle-adjacencies (each triangle lies in exactly two facets
of each sphere, and both are common), hence the two coherent orientations agree on them up to one global sign, which is
absorbed in the convention that makes the old map same-sign with s = +1.
*Gap (FIXABLE):* for j = V'−1 the text's "same relative label order / N in the position of j+1" is false: N gets the largest
new label while j+1 = 0 is the smallest, so the sorted determinant of {j, N, k, k+1} is −½ det(old sorted) (a 3-cycle of
columns), and eps must flip correspondingly — the text does not say so. Fix in one line: the label rotation i → i+1 is an
orientation-preserving automorphism of ∂C(V,4) (I checked λ = eps(rot G)·eps(G)·sign(rot G) = +1 for V = 6..15; Theorem C
is rotation-invariant), so WLOG 1 ≤ j ≤ V'−2. Verified independently: at δ = 0 exactly, for every V' = 5..29 and every j
(wrap included), all facets except the two step-3 facets have nonzero det and one common value of eps·sign det, and the two
step-3 facets have det = 0 — i.e. steps 1–2 hold verbatim with the new labels and the new eps. (`referee_checks.py`, check 1.)

**Step 3.** CORRECT. The two determinants are *exactly* δ f_1(g), δ f_2(g) (not just to first order). Kernels differ iff
det(C_{j−1}, C_j, C_{j+1}, C_{j+2}) ≠ 0, which is general position of the Theorem C map (min |det| over all 4-sets ≥ 3·10⁻⁴
for V' ≤ 29, check 2; the paper's general-position claim for Theorem C is the only input). Independent f_1, f_2 ⇒ (f_1, f_2)
is onto R², so every sign pattern is an open cone; "both positive" means sign f_i = eps of the new run-of-4 facets, attainable.
Note that the required δ depends on g; fix g first, then δ — the text has this order implicitly, say it.

**Step 4.** CORRECT as stated but it leans on Theorem L more than necessary, and one hypothesis is unargued.
(i) "Γ and −Γ were at positive distance": this needs justification; it follows from general position (a point of a_i
antipodal to a point of a_k gives a nonneg. dependence among C_i, C_{i+1}, C_k, C_{k+1}, impossible when all 4×4 minors,
and hence all triples, are independent). (ii) Cleaner invariance: at δ = 0 the new polygon is the *same set* as Γ (a_j is
merely subdivided at its geodesic midpoint — |C_j| = |C_{j+1}| = √2, so the chord midpoint normalises to the arc midpoint), so
lk is unchanged exactly, and for small δ by continuity of lk on disjoint pairs. (iii) Orientation sign of Theorem L: nothing
is assumed beyond "deg = ½ lk with one fixed convention for all V and both parities"; since all s_G = +1 forces M_4 ≥ 0, even
|deg| = D(V) would suffice. I cannot check Theorem L itself (paper 1 not supplied). *Suggested fix that removes Theorem L
entirely:* use deg = Σ_{G : y ∈ cone(C_G)} s_G for a generic y (the regular-value count, which is also how M_4 is defined).
At δ = 0 the cones of {j, N, k, k+1} and {N, j+1, k, k+1} subdivide the old cone of {j, j+1, k, k+1}, and the two step-3
cones are 3-dimensional; for fixed generic y and small δ no membership changes, all s = +1, so deg is unchanged. Elementary.

**Step 5 / conclusion.** CORRECT. Generic g in an open cone avoids the finitely many hyperplanes {det(g, C_a, C_b, C_c) = 0}
needed where the zeroth-order minor vanishes. D(V) = D(V−1) for even V ✓. Together with Theorem C (odd V ≥ 5) and the P229
bound (taken as given), **max same-sign degree = D(V) for every V ≥ 5 is established**, modulo paper 1's Theorem C
(same-sign, degree D(V'), general position) and Theorem L (or the elementary replacement above). V = 6 is not in the
shipped check (it starts at V' = 7); I checked V' = 5: same-sign g found for all j, M_4 = 1 = D(6) at all vertices.

**insertion_check.py.** Fair as a check of the *conclusion* (existence, every j, every even V ≤ 30), not of the proof's steps
(it searches g at random rather than from the cone; eps conventions are untested; check 1 above covers those). Two caveats:
δ = 10⁻⁵ with |g| = 1 is within a factor ~5 of the smallest zeroth-order facet determinant at V = 30 (1.5·10⁻⁴), so do not push
V higher with this δ; and the round(10¹⁵) assertion cannot distinguish an exact zero minor from a tiny one (the doc says so).

## B. Section 8 (P230). Verdict: **CORRECT as computation; the induction remark is CORRECT; one overreach in wording.**

**Encoding.** Sound and exact: p → (s_G = +1 ∧ all four coords negative), (s_G = −1 ∧ all negative) → n; so Σp − Σn ≤ M_4(0) for
every model and equality is attainable; the at-least sweep returns max M_4(0). Clause signs checked literal by literal. The
staircase is exactly the (V−3)(V−4)/2 facets avoiding 0.
**Numbers.** All reproduced: GP 3,3,6,6,10,10 = D(V), no-GP 3,4,7,9,13,16; row max = ⌈L/2⌉ and row-pair max = L−1 for all rows
at V = 10,11,12; first-r-rows lines for V = 10, 11, 12; the three trade-off tables. Not reproducible from the shipped code:
"minimal vertex core at V = 8, 10 is one vertex" (section 8) and the 72-case block probe (section 4) — mark them as such.
**Induction remark.** CORRECT. Rows ≥ 3 are the facets avoiding {0,1,2}; on labels {0,3,…,V−1} these are exactly the facets
of C(V−2,4) avoiding 0 (same 4-sets), the GP clauses of the subset are a subset, and I checked eps_V = eps_{V−2} on them for
V = 7..15 (check 4; even a global sign would not matter, since chi → −chi negates M_4 and preserves GP). So with
m(V) := max M_4(0) under GP: m(V) ≤ max(b + m(V−2), max_{A>b}(A+B)), and D(V) − D(V−2) = b. Hence (S_V) for all V ⟹ m(V) = D(V)
for all V by induction (base V ≤ 12 computed) ⟹ |deg| ≤ D(V) for every mixed map. The reduction is right, and it also works
inside realisable maps (restriction to a subset of points is realisable). (S_V) is verified only at V = 10, 11, 12.
**Geometric reading.** Right, with one sign subtlety to state. Projecting along u = −C_v: u ∈ int cone(C_G) ⟺ u = p + q with
p ∈ a_i, q ∈ a_j ⟺ π(a_i) ∩ π(−a_j) ≠ ∅ with a_i above −a_j (p = −q + u); all-positive coordinates is the same crossing with
a_i below. Adjacent arcs never cross in general position (3 vectors + u dependent), so "non-adjacent" is automatic. Crossing
sign: det(u, p, t_1, t_2) = −αγ det(C_i, C_{i+1}, C_j, C_{j+1}) at an over-crossing, and +αγ(…) at an under-crossing; with
eps ≡ +1 on the D_0 staircase (confirmed, check 4) the crossing sign is ±s_G globally for over-crossings and ∓s_G for
under-crossings. "Over minus under = winding-number difference, nothing new" and the identities with w_v, X, M^(k) rest on
paper 1 and are not checkable here. **Section 6 correction:** right at V ≤ 12 — full GP at one vertex already gives D(V), so the
struck claim (which rested on GP restricted to a window) was wrong; it is a computation, not a theorem.

## C. Overstatements relative to what is proved or computed
1. Section 1, "for any sign assignment satisfying GP … max deg = D(V)": a chirotope has no degree; write max_v M_4(v) ≤ D(V)
   (P229 is per-vertex) and "attained by real maps".
2. Section 8 title/"single vertex suffices"/"the mixed-sign obstruction is per vertex": computed for V = 7..12 only; the
   general statement is exactly the conjecture (S_V) ⟹ m(V) = D(V). Say "at V ≤ 12".
3. Section 3, "Section 8 reduces it, at one vertex, to (S_V)": correct, but add that (S_V) is checked only at V = 10, 11, 12 and
   that proving it for all V would settle the whole mixed upper bound on C(V,4) (worth saying — it is the real prize).
4. Section 8, "rows ⌈L/2⌉ for every row": computed at V = 10–12; the rank-2 argument does give the upper bound in general
   (positive sectors containing −v′ are never consecutive on a path, negatives subtract), so this one can be stated as a lemma
   if the two-line proof is written out.
5. "Lemma A predicts", "11-29 one-view cores", "Theorem S", "unique extremal chirotope at V = 9, 11, 13", sections 6–7 stored-map
   observations, and the paper-1 identities: all attributed to material not in the package; I did not verify them.
6. Section 1b, "verified numerically for every insertion position, V = 8..30": true, but add V = 6 (now checked) and the
   δ-vs-margin caveat above.

## Bottom line
Section 1b is a correct proof after the two text fixes (wrap-around via rotation symmetry; disjointness of Γ, −Γ from general
position, or better, replace Theorem L by the regular-value count). The headline "max same-sign degree on C(V,4) is exactly
D(V) for every V" stands, conditional only on paper 1's Theorem C. Section 8 is a clean and fully reproduced computation; its
one conceptual claim (the induction/reduction to (S_V)) is right. Next: prove (S_V) — in the S² picture, A > b means the
2-arc wedge carries more over-crossings than one row allows, and the trade-off tables say each excess costs ≥ 1 later.
