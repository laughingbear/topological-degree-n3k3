# Cold review of `topdeg-rung2-chain-proof-2026-12-07.md` (rung 2 for every even V; P246–P248)

Referee: Claude Fable 5.1, cloud session, 2026-12-07 ~07:55–08:25 PT. Cold: I had not seen the record or the scripts.
Package: `rung2-review-2026-12-07.zip` (claim, SV-strip excerpt, scoping record, p245f/p246/p247/p248 code + logs).
Referee code (own encoder, the project's helpers were NOT imported): `referee-rung2-2026-12-07.zip` → `ref/enc.py`
(conventions), `ref/eps_check.py`, `ref/sat_rung2.py`, `ref/sat_more.py`, `ref/chain.py`, `ref/maxplus.py`, logs in
`ref/*.log`, `ref/certificate.json`. Everything runs from a clean directory with `python3 -I`; chain build 97 s on
2 cores, max-plus 10 s, all SAT runs < 30 s in total.

## Verdict in one line
**The theorem of section 0 stands: every number in sections 0–2 reproduces exactly with an independent encoder, the
chain is an exact reformulation of the relaxation R(V), the periodicity certificate (n₀ = 5, +3 per two columns, full
support) reproduces, and the induction is valid as written. No fatal or must-fix error. Caveat 4 (ε = +1 on every
staircase cell for all V) is a three-line Vandermonde argument, given below.**

## My encoder (independence)
`ref/enc.py`: one variable per sorted 4-subset, χ(t) = sign(sorting permutation) · x[sorted t] (inversion count);
3-term GP written from the three terms χ(stab)χ(stcd), −χ(stac)χ(stbd), χ(stad)χ(stbc) "not all equal" (16 clauses
per (σ, 4-set), by enumeration of the 64 assignments; 252 000 relations on 200 random Gaussian rank-4 configurations:
0 violations); sink of 0 = "χ(G with a-th vertex ↦ 0) = −χ(G) for all four a" (checked against the real cone test
C₀ = Σ λ_a g_a, all λ_a < 0, on 14 000 random facets: 0 mismatches); ε_G computed TWO ways — (i) coherence
propagation across ridges from ε(0,1,2,3) = +1 (own implementation of ∂[g₀g₁g₂g₃] = Σ(−1)^i[...]), (ii) sign
det[hom p; hom g₀; …; hom g₃] on the polynomial moment curve with p interior — identical on every facet for
V = 7..20, 30, 41; sink literals p_G ↔ (χ(G) = ε_G ∧ sink), n_G ↔ (χ(G) = −ε_G ∧ sink) as FULL equivalences (the
authors' one-directional p230 encoding is sound for the lower-bound objective; mine removes the question); seqcounter
cardinality on (p_G, ¬n_G) for "Σσ ≥ t", t probed upward.

## 1. SAT, family of 7-sets {0,1,2,3,4,j,j+1}, 5 ≤ j ≤ V−2 (incl. {0..5}) — `sat_rung2.py`, `sat_more.py`
| V | b | law = 3b−3 | 6-sets / relations | cells rows 1–4 | Σσ ≥ law | Σσ ≥ law+1 |
|---|---|---|---|---|---|---|
| 10 | 3 | 6 | 25 / 375 | 18 | SAT | UNSAT |
| 12 | 4 | 9 | 37 / 555 | 26 | SAT | UNSAT |
| 14 | 5 | 12 | 49 / 735 | 34 | SAT | UNSAT |
| 16 | 6 | 15 | 61 / 915 | 42 | SAT | UNSAT |
Bound holds and is attained at all four V (as claimed by P245f/P246a). Extra, same encoder: V = 18 → 18, V = 20 → 21
(= 3b−3, SAT/UNSAT); odd V = 11, 13, 15, 17 → 8, 11, 14, 17 = (3V−17)/2 (SAT at it, UNSAT at +1); V = 7, 8, 9 → 3, 3, 5.
With ALL 3-term GP relations (not only the family): V = 10, 11, 12, 13, 14, 16 give the same maxima 6, 8, 9, 11, 12, 15
(SAT at law, UNSAT at law+1; V = 16 in 9 s). So the law is sharp under all GP at V = 16 too, which the record only
claims for 10, 12, 14.

## 2. Chain rebuilt independently — `chain.py`, `maxplus.py`
States: 6-point sign vectors on {0,1,2,3,4,J} satisfying the 15 three-term relations, by brute force over 2¹⁵:
**3840**. Transitions: per τ a fresh CaDiCaL on the 35-variable 7-point GP CNF (7 six-subsets × 15 relations) with
τ as units, models enumerated by blocking the 20 K-signs: **908 extensions for every τ, 3 486 720 in total**;
distinct (τ, τ') pairs **460 800**; M entries (×4 for (β, β')) **1 843 200**; start vector over (τ₆, β₆) with
β₆ = χ(0,4,J,K) read from the same 7-point enumeration (J = 5, K = 6; cells (1,3),(1,4),(2,4),(1,5),(2,5),(3,5)):
support **7680**, max **3**, min −1. Row-4 weight: max over the two column-local signs of σ(4,j), i.e.
+1 iff χ(0,4,J,K) = +1 ∧ β = +1 ∧ β' = −1, else 0 (see §4).
Value(n), n = 0..40: **3, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38,
39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 56, 57, 59, 60, 62** — identical to p247/p248. Value(V−7) = 6, 9, 12, 15 at
V = 10..16 = the SAT values of §1; also = SAT at V = 7, 8, 9, 11, 13, 15, 17, 18, 20 (nine more independent agreements
between the chain and the direct SAT of R(V)). All counts (3840, 908, 3 486 720, 1 843 200, 7680, 3) agree with the
authors'. Nothing differs, so there is nothing to adjudicate.

## 3. Periodicity certificate and induction
Support of v_n is 7680 for every n = 0..40 (all states reachable from the start, as claimed). First n₀ with
v_{n₀+2}(s) = v_{n₀}(s) + 3 on every state: **n₀ = 5** (sets of v_{n+2} − v_n: n = 0: {2,3,4,5}; n = 1, 2, 3: {2,3,4};
n = 4: {3,4}; n ≥ 5: {3}). Induction as written in section 2: v_{n+1} = v_n ⊗ M with one fixed M (relabelling
J, K ↦ j, j+1 preserves order; the last column j = V−2 is an ordinary column since β_{V−1} is free), ⊗ commutes with
adding a constant to a full-support vector, so v_{n₀+2} = v_{n₀} + 3 ⇒ v_{n+2} = v_n + 3 for all n ≥ n₀ (one base
case suffices; the n₀+1 case follows by one more ⊗M). Hence Value(n+2) = Value(n) + 3 for n ≥ 5; with Value(3) = 6,
Value(5) = 9, Value(6) = 11: Value(n) = (3n+3)/2 for odd n ≥ 1 and (3n+4)/2 for even n ≥ 2 (both verified for all
n ≤ 40). Odd n = V−7 ≥ 3 gives 3b − 3 at every even V ≥ 10. **Valid.** (Only n = 3, 5, 6 and the certificate at n₀ = 5
are logically needed; the n ≤ 40 table is a redundant check.)

## 4. Exactness of the chain for R(V), and the row-4 bits
Relations of R(V) all lie inside one 7-set, so a model is determined, as far as the constraints go, by its
restrictions E_j (j = 5..V−2) to the 7-sets, which satisfy all 3-term GP on their 6-subsets and agree pairwise on
{0..4, j+1} (consecutive) and hence on {0..4} (all); conversely any such sequence extends to a model by choosing the
remaining signs freely. Objective: I listed the 4-sets entering rows 1–4 (cells and their four 0-substitutions) at
V = 16: 139 of them, of which exactly 27 lie in NO family 6-set, all from row 4: for cell (4,j) they are {4,5,j,j+1},
{0,5,j,j+1} (each in exactly one cell: column-local) and {0,4,5,j} for j ≥ 7 (shared by cells (4,j−1) and (4,j):
the state bit); {0,4,5,6} IS inside {0..6}, hence read from E₅ (the start), and {0,4,j,j+1} is inside the 7-set.
Rows 1–3 are entirely inside the 7-sets. Row-4 sink, brute force over its five signs with my χ: σ(4,j) = +1 iff
χ(45JK) = +1, χ(05JK) = −1, χ(04JK) = +1, β = +1, β' = −1; σ = −1 iff all five opposite; otherwise 0. Since
χ(45JK), χ(05JK) are unconstrained and private to the cell, max over them is +1 iff (χ(04JK), β, β') = (+,+,−) and 0
otherwise — never forced negative. Maximising column-local free signs independently is legitimate (each appears in
one summand and no constraint), and β-bits are carried exactly as state. So max over R(V) = Value(V−7): **both
directions hold as written**, and the SAT/chain agreement at twelve values of V confirms it numerically.

Caveat 4 (ε = +1 on all staircase cells, all V): on the moment curve γ(t) = (t, t², t³, t⁴),
det[1 γ(t); 1 γ(t₀); …; 1 γ(t₃)] = Π_k (t_k − t) · Π_{k<l}(t_l − t_k) (Vandermonde), so its sign at a vertex t ∉ G is
(−1)^{#{k : t_k < t}}. For a facet G = {i,i+1,j,j+1} with i+1 < j and no wrap (every staircase cell, and (0,1,2,3))
that count is 0, 2 or 4 for every other vertex, so all other vertices, hence an interior point p, lie on the
positive side: ε_G := sign det[hom p; hom G] = +1. This ε is the coherent boundary orientation (the positively
oriented 4-simplices conv(p, G) triangulate the polytope, so Σ ε_G G is a cycle), normalised by ε(0,1,2,3) = +1 as
in `orient`; for a wrapping facet {0, i, i+1, V−1} the count is 1 or 3, ε = −1 (also what the propagation returns).
Checked numerically for V = 7..20, 30, 41 (propagation = determinant on every facet; +1 on every staircase cell).
Independently of this, the global sign of ε is immaterial: χ ↦ −χ preserves GP and the sink condition and flips
every σ, so only the relative sign of ε across the staircase cells enters, and that is constant by the argument above.

## 5. Errors, gaps, overclaims
- **None fatal, none must-fix.**
- minor: caveat 4 is open in the record; the argument above closes it and should be written in (it is also what the
  P226/P230 code assumes silently via `orient`'s normalisation at (0,1,2,3)).
- minor: "(3V−17)/2 for odd V ≥ 11" also holds at V = 9 (Value(2) = 5); V = 7 (Value(0) = 3 ≠ 2) is the only
  exception. Harmless as stated.
- minor: sharpness under ALL GP is claimed only for V = 10, 12, 14 (P233/P234, not in the package); it also holds at
  V = 11, 13, 16 by my all-GP SAT. The record's "tight at every even V by construction" is tightness in R(V) only,
  which the text does say.
- minor: section 0 defines the sink condition by reference to code (`p230 sink_vars`); the mathematical statement
  (four substitutions, alternating convention) is in the excerpt and should be inlined in the proof record. The
  p230 encoding is one-directional (p → sink, sink → n), which is sound for "Σσ ≥ t" but is worth stating in the
  record, not only in a code comment.
- minor: "the finite checks (n ≤ 40)" — only n = 3, 5, 6 and the certificate at n₀ = 5 are needed; fine.
- scope (not an error): the result is for the GP relaxation R(V) at the single vertex 0 with the sink/orientation
  definitions of the excerpt taken as given; that these definitions are the right ones for the topological-degree
  setting is outside this package (reviewed earlier, per the excerpt's "CONFIRMED" tags).

**The theorem of section 0 stands: max over R(V) of rows 1–4 is 3b − 3 for every even V ≥ 10 (and (3V−17)/2 for odd
V ≥ 9), hence rung 2 of the prefix law holds in the GP relaxation at one vertex for all even V.**
